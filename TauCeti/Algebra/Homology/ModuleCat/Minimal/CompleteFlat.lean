/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Minimal.Basic
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.ModuleCat.Minimal.Retract
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Orthonormalizable

/-!
# Minimal deformation retracts of complete flat complexes

Let `(R, 𝔪)` be a local ring and `C` a complex of flat `𝔪`-adically complete `R`-modules with only
finitely many nonzero terms. The terms may have infinite rank: they are the completions of free
modules on lifted residue bases (`TauCeti.IsOrthonormalizable.of_flat`), not free modules. Then `C`
has a *minimal* deformation retract `N`: a complex of flat complete modules whose differentials
land in `𝔪` times their targets, with chain maps `N ⟶ C` and `C ⟶ N` whose composite `N ⟶ C ⟶ N`
is `𝟙 N` on the nose and whose composite `C ⟶ N ⟶ C` is homotopic to `𝟙 C`. The terms of `N` are
direct summands of those of `C`, so a bounded cochain complex retracts onto a minimal one in the
same term interval. Such complete flat complexes, with terms of infinite rank, are the coefficient
complexes on which Pilloni studies ordinary parts of locally finite endomorphisms; the minimal
retract reduces questions about them to their residual cohomology.

Unlike the finite free case (`HomologicalComplex.exists_isMinimal_homotopyEquiv`), where disks are
cancelled one rank at a time, a differential `d : Cⁱ ⟶ Cʲ` is cancelled at once. A generalized
inverse `σ : Cʲ ⟶ Cⁱ` with `σ ∘ d ∘ σ = σ` and `d ∘ σ ∘ d = d` modulo `𝔪`
(`TauCeti.IsOrthonormalizable.exists_comp_comp_eq_self_and_sub_mem`) splits off the contractible
summand on which `d` is invertible (`HomologicalComplex.exists_homotopyEquiv_of_comp_d_comp_eq`),
and the restriction of `d` to the remaining summand vanishes modulo `𝔪`. A retract keeps every
differential which already vanishes modulo `𝔪`, so cancelling each of the finitely many nonzero
differentials in turn ends at a minimal complex.

## Main results

* `HomologicalComplex.exists_isMinimal_homotopyEquiv_of_flat`: a complex of flat complete modules
  over a local ring with finitely many nonzero terms has a minimal deformation retract with flat
  complete terms.
* `CochainComplex.exists_isMinimal_homotopyEquiv_of_flat`: the same for a bounded cochain complex,
  with the minimal retract supported in the same interval.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weight*, Duke Math.
  J. 169 (2020), §2.2, Propositions 2.2.1 and 2.2.2.
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §7.2, Lemmas 7.5 to 7.7.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u v

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- A retract by chain maps keeps every differential that lands in `I` times its target. -/
private theorem range_d_le_smul_top_of_retract {N C : HomologicalComplex (ModuleCat.{v} R) c}
    (i : N ⟶ C) (s : C ⟶ N) (h : i ≫ s = 𝟙 N) (I : Ideal R) {k l : ι}
    (hkl : LinearMap.range (C.d k l).hom ≤ I • (⊤ : Submodule R (C.X l))) :
    LinearMap.range (N.d k l).hom ≤ I • (⊤ : Submodule R (N.X l)) := by
  rintro _ ⟨x, rfl⟩
  have hd : N.d k l = i.f k ≫ C.d k l ≫ s.f l := by
    rw [← Category.assoc, i.comm, Category.assoc, ← comp_f, h, id_f, Category.comp_id]
  rw [hd]
  exact Submodule.smul_top_le_comap_smul_top I (s.f l).hom (hkl ⟨(i.f k).hom x, rfl⟩)

/-- The terms of a retract of a complex of flat complete modules are flat and complete. -/
private theorem flat_and_isAdicComplete_of_retract {N C : HomologicalComplex (ModuleCat.{v} R) c}
    (i : N ⟶ C) (s : C ⟶ N) (h : i ≫ s = 𝟙 N) (I : Ideal R) (k : ι) [Module.Flat R (C.X k)]
    [IsAdicComplete I (C.X k)] : Module.Flat R (N.X k) ∧ IsAdicComplete I (N.X k) := by
  have hsi : (s.f k).hom ∘ₗ (i.f k).hom = LinearMap.id := by
    rw [← ModuleCat.hom_comp, ← comp_f, h, id_f, ModuleCat.hom_id]
  have hleft : Function.LeftInverse (s.f k).hom (i.f k).hom := fun x ↦ congr($hsi x)
  have : IsHausdorff I (N.X k) := .of_injective I _ hleft.injective
  have : IsPrecomplete I (N.X k) := .of_surjective I _ hleft.surjective
  exact ⟨.of_retract _ _ hsi, {}⟩

variable [IsLocalRing R]

/-- **Cancelling a differential of a complete flat complex.** Let `C` be a complex of flat
`𝔪`-adically complete modules over a local ring `(R, 𝔪)` and `d : Cⁱ ⟶ Cʲ`, with `i ≠ j`, one of
its differentials. Then `C` has a deformation retract `N` whose differential `Nⁱ ⟶ Nʲ` lands in
`𝔪 Nʲ`. -/
private theorem exists_homotopyEquiv_range_d_le (C : HomologicalComplex (ModuleCat.{v} R) c)
    [∀ k, Module.Flat R (C.X k)] [∀ k, IsAdicComplete (maximalIdeal R) (C.X k)] {i j : ι}
    (hij : c.Rel i j) (hne : i ≠ j) :
    ∃ (N : HomologicalComplex (ModuleCat.{v} R) c) (e : HomotopyEquiv N C),
      e.hom ≫ e.inv = 𝟙 N ∧
        LinearMap.range (N.d i j).hom ≤ maximalIdeal R • (⊤ : Submodule R (N.X j)) := by
  have := TauCeti.IsOrthonormalizable.of_flat (R := R) (V := C.X j)
  obtain ⟨σ, hσ, hσd⟩ := TauCeti.IsOrthonormalizable.exists_comp_comp_eq_self_and_sub_mem
    (I := maximalIdeal R) (C.d i j).hom
  obtain ⟨N, e, he, hker, -⟩ := C.exists_homotopyEquiv_of_comp_d_comp_eq (ModuleCat.ofHom σ) hij
    hne (by ext x; exact congr($hσ x))
  refine ⟨N, e, he, ?_⟩
  -- On the image `y` of `Nⁱ`, `σ ∘ d` vanishes, so `d y = d y - d (σ (d y))` lies in `𝔪 Cʲ`.
  rintro _ ⟨x, rfl⟩
  have hy : σ ((C.d i j).hom ((e.hom.f i).hom x)) = 0 := congr($hker x)
  have hd : (N.d i j).hom x = (e.inv.f j).hom ((C.d i j).hom ((e.hom.f i).hom x)) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Category.assoc, e.hom.comm,
      Category.assoc, ← comp_f, he, id_f, Category.comp_id]
  have hmem := hσd ((e.hom.f i).hom x)
  rw [hy, map_zero, sub_zero] at hmem
  rw [hd]
  exact Submodule.smul_top_le_comap_smul_top _ (e.inv.f j).hom hmem

/-- A complex vanishing outside a finite set `S` of degrees is minimal as soon as its
differentials between degrees in `S` are. -/
private theorem isMinimal_of_forall_mem (S : Finset ι) (D : HomologicalComplex (ModuleCat.{v} R) c)
    (hDS : ∀ k ∉ S, IsZero (D.X k))
    (h : ∀ k ∈ S, ∀ l ∈ S,
      LinearMap.range (D.d k l).hom ≤ maximalIdeal R • (⊤ : Submodule R (D.X l))) :
    D.IsMinimal := by
  refine (isMinimal_iff_range_le_maximalIdeal_smul).2 fun k l ↦ ?_
  by_cases hkl : k ∈ S ∧ l ∈ S
  · exact h k hkl.1 l hkl.2
  have : D.d k l = 0 := by
    rcases not_and_or.mp hkl with hk | hl
    · exact (hDS k hk).eq_of_src _ _
    · exact (hDS l hl).eq_of_tgt _ _
  simp [this]

/-- **Minimal deformation retracts of complete flat complexes.** A complex `C` of flat
`𝔪`-adically complete modules over a local ring `(R, 𝔪)`, with finitely many nonzero terms and
indexed by a shape without loops, retracts by deformation onto a minimal complex `N` of flat
`𝔪`-adically complete modules: there are chain maps `e.hom : N ⟶ C` and `e.inv : C ⟶ N` with
`e.hom ≫ e.inv = 𝟙 N` and `e.inv ≫ e.hom` homotopic to `𝟙 C`. As a retract, `N` vanishes in every
degree where `C` does. -/
theorem exists_isMinimal_homotopyEquiv_of_flat (hc : ∀ k, ¬ c.Rel k k)
    (C : HomologicalComplex (ModuleCat.{v} R) c) [∀ k, Module.Flat R (C.X k)]
    [∀ k, IsAdicComplete (maximalIdeal R) (C.X k)] (hC : {k | ¬ IsZero (C.X k)}.Finite) :
    ∃ (N : HomologicalComplex (ModuleCat.{v} R) c) (e : HomotopyEquiv N C),
      N.IsMinimal ∧ e.hom ≫ e.inv = 𝟙 N ∧ (∀ k, IsZero (C.X k) → IsZero (N.X k)) ∧
        ∀ k, Module.Flat R (N.X k) ∧ IsAdicComplete (maximalIdeal R) (N.X k) := by
  classical
  set S := hC.toFinset
  -- The differentials between nonzero terms that do not yet land in `𝔪` times their targets.
  let bad (D : HomologicalComplex (ModuleCat.{v} R) c) : Finset (ι × ι) :=
    (S ×ˢ S).filter fun kl ↦
      ¬ LinearMap.range (D.d kl.1 kl.2).hom ≤ maximalIdeal R • (⊤ : Submodule R (D.X kl.2))
  -- Induction on the number of such differentials, over complexes vanishing outside `S`.
  suffices H : ∀ (n : ℕ) (D : HomologicalComplex (ModuleCat.{v} R) c)
      [∀ k, Module.Flat R (D.X k)] [∀ k, IsAdicComplete (maximalIdeal R) (D.X k)],
      (∀ k ∉ S, IsZero (D.X k)) → (bad D).card ≤ n →
      ∃ (N : HomologicalComplex (ModuleCat.{v} R) c) (e : HomotopyEquiv N D),
        N.IsMinimal ∧ e.hom ≫ e.inv = 𝟙 N ∧ (∀ k, IsZero (D.X k) → IsZero (N.X k)) ∧
          ∀ k, Module.Flat R (N.X k) ∧ IsAdicComplete (maximalIdeal R) (N.X k) from
    H _ C (fun k hk ↦ by simpa [S] using hk) le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D _ _ hDS hn
  obtain hbad | ⟨⟨i, j⟩, hij⟩ := (bad D).eq_empty_or_nonempty
  · refine ⟨D, HomotopyEquiv.refl D, isMinimal_of_forall_mem S D hDS fun k hk l hl ↦ ?_,
      by simp, fun _ h ↦ h, fun k ↦ ⟨inferInstance, inferInstance⟩⟩
    by_contra h
    exact Finset.notMem_empty (k, l)
      (hbad ▸ Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hk, hl⟩, h⟩)
  obtain ⟨hijS, hij⟩ := Finset.mem_filter.1 hij
  have hrel : c.Rel i j := by
    by_contra h
    simp [D.shape i j h] at hij
  obtain ⟨N, e, he, hNij⟩ := D.exists_homotopyEquiv_range_d_le hrel fun h ↦ hc i (h ▸ hrel)
  have hN := flat_and_isAdicComplete_of_retract e.hom e.inv he (maximalIdeal R)
  have : ∀ k, Module.Flat R (N.X k) := fun k ↦ (hN k).1
  have : ∀ k, IsAdicComplete (maximalIdeal R) (N.X k) := fun k ↦ (hN k).2
  -- `N` is a retract of `D` in each degree, so it vanishes where `D` does.
  have hND (k : ι) (hk : IsZero (D.X k)) : IsZero (N.X k) := by
    have : IsSplitMono (e.hom.f k) := IsSplitMono.mk' ⟨e.inv.f k, by rw [← comp_f, he, id_f]⟩
    exact hk.of_mono (e.hom.f k)
  -- Every differential of `N` that is bad was bad for `D`, and `Nⁱ ⟶ Nʲ` is no longer bad.
  have hlt : (bad N).card < (bad D).card := by
    refine Finset.card_lt_card ⟨fun kl hkl ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨hklS, hkl⟩ := Finset.mem_filter.1 hkl
      exact Finset.mem_filter.2 ⟨hklS, fun h ↦ hkl
        (range_d_le_smul_top_of_retract e.hom e.inv he _ h)⟩
    · exact (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hijS, hij⟩))).2 hNij
  obtain ⟨N', e', hN', he', hN'N, hflat⟩ :=
    ih _ (lt_of_lt_of_le hlt hn) N (fun k hk ↦ hND k (hDS k hk)) le_rfl
  exact ⟨N', e'.trans e, hN', by simp [reassoc_of% he, he'], fun k hk ↦ hN'N k (hND k hk),
    hflat⟩

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **Minimal deformation retracts of bounded complete flat complexes.** A cochain complex of flat
`𝔪`-adically complete modules over a local ring `(R, 𝔪)`, concentrated in degrees `a ≤ k ≤ b`,
retracts by deformation onto a minimal complex of flat `𝔪`-adically complete modules concentrated
in the same degrees. -/
theorem exists_isMinimal_homotopyEquiv_of_flat (C : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    [C.IsStrictlyGE a] [C.IsStrictlyLE b] [∀ k, Module.Flat R (C.X k)]
    [∀ k, IsAdicComplete (maximalIdeal R) (C.X k)] :
    ∃ (N : CochainComplex (ModuleCat.{v} R) ℤ) (e : HomotopyEquiv N C),
      N.IsMinimal ∧ e.hom ≫ e.inv = 𝟙 N ∧ N.IsStrictlyGE a ∧ N.IsStrictlyLE b ∧
        ∀ k, Module.Flat R (N.X k) ∧ IsAdicComplete (maximalIdeal R) (N.X k) := by
  obtain ⟨N, e, hN, he, hzero, hflat⟩ := HomologicalComplex.exists_isMinimal_homotopyEquiv_of_flat
    (fun k ↦ by simp) C (C.finite_setOf_not_isZero_X a b)
  exact ⟨N, e, hN, he, (isStrictlyGE_iff N a).2 fun k hk ↦ hzero k
    (C.isZero_of_isStrictlyGE a k hk), (isStrictlyLE_iff N b).2 fun k hk ↦ hzero k
    (C.isZero_of_isStrictlyLE b k hk), hflat⟩

end CochainComplex
