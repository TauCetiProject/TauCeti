/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Parabolic.Graded
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Center
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.Reductive.ChevalleyRestriction
import TauCeti.Algebra.Lie.Subalgebra.Cartan.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Product
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators
import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration
import TauCeti.RingTheory.Finiteness.Comp

/-!
# Finiteness of the relative Harish-Chandra homomorphism

Let `𝔤` be a finite-dimensional reductive Lie algebra over an algebraically closed field of
characteristic zero, graded by `ℤ` through the eigenvalues of `ad h` for an element `h`. Its piece
`𝔪` of degree zero is the Levi factor of the parabolic subalgebra of nonnegative degrees, and the
sum `𝔫` of the pieces of positive degree is the nilradical of this parabolic subalgebra. This file
proves that the relative Harish-Chandra homomorphism `Z(U(𝔤)) → Z(U(𝔪))`
(`TauCeti.gradedCenterHom`) makes `Z(U(𝔪))` a finite module over `Z(U(𝔤))`.

It follows that finiteness under the centre of the enveloping algebra, one of the conditions
defining automorphic forms, passes from a vector `v` of a `𝔤`-module to `r v`, for a linear map `r`
to an `𝔪`-module which intertwines the actions of `𝔪` and kills `𝔫 V`.

## Strategy

The associated graded map of the relative Harish-Chandra homomorphism is the map of invariants
`S(𝔤)^𝔤 → S(𝔪)^𝔪` induced by the projection `𝔤 → 𝔪`. A filtered argument shows that the former is
finite when the latter is. For the latter, `𝔤` and `𝔪` have a common Cartan subalgebra, and by
Chevalley's restriction theorem `S(𝔪)^𝔪` embeds into the symmetric algebra of the Cartan
subalgebra, which is a finite module over the Noetherian ring `S(𝔤)^𝔤`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.parabolicCenterHom_lieInvariantsCenterEquiv_sub_mem`: the
  leading term of the relative Harish-Chandra homomorphism is the map of rings of invariants.
* `TauCeti.UniversalEnvelopingAlgebra.finite_parabolicCenterHom`: a relative Harish-Chandra
  homomorphism is finite if the map of invariants `S(L)^L → S(M)^M` is.
* `TauCeti.finite_gradedCenterHom`: `Z(U(𝔪))` is a finite module over `Z(U(𝔤))`.
* `TauCeti.isCenterFinite_gradedLevi`: finiteness under the centre passes to `𝔪`.

## References

* Harish-Chandra, *Automorphic Forms on Semisimple Lie Groups*, Lecture Notes in Math. 62 (1968),
  for the finiteness of the centre of a Levi factor and its use for constant terms.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
* J. Dixmier, *Enveloping Algebras*, AMS GSM 11 (1996), §§7.3–7.4.
-/

public section

namespace TauCeti

namespace UniversalEnvelopingAlgebra

/-! ### Finiteness from the associated graded map -/

section General

open _root_.TauCeti.SymmetricAlgebra

variable {R L M : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieRing M] [LieAlgebra R M] {A B : LieSubalgebra R L}
  [Module.Free R A] [Module.Free R B]
  (hAB : IsCompl A.toSubmodule B.toSubmodule) (q : B →ₗ⁅R⁆ M)
  (hq : ∀ m, ∃ b : B, q b = m ∧ ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A)

local notation "𝒜" => Subalgebra.grading (lieInvariants R M M) (homogeneousSubmodule R M)

/-- **The leading term of the relative Harish-Chandra homomorphism**, over a `ℚ`-algebra and with
`A` and `B` free: on the symmetrization of a Lie invariant `p` of degree at most `n` it agrees with
the symmetrization of the image of `p` under `S(L)^L → S(M)^M` up to PBW degree below `n`. -/
theorem parabolicCenterHom_lieInvariantsCenterEquiv_sub_mem {n : ℕ}
    {p : lieInvariants R L L}
    (hp : (p : SymmetricAlgebra R L) ∈ Algebra.wordFiltration (SymmetricAlgebra.ι R L) n) :
    parabolicCenterHom hAB q hq (lieInvariantsCenterEquiv R L p) -
        lieInvariantsCenterEquiv R M (parabolicInvariantsHom hAB q hq p) ∈
      centerPBWFiltrationPrevious R M n := by
  rw [mem_centerPBWFiltrationPrevious]
  simpa using parabolicProjection_pbwSymmetrizationMap_sub_mem_pbwFiltrationPrevious hAB q hp

/-- The symmetrization of `σ(a) g` and the product of the relative Harish-Chandra homomorphism at
the symmetrization of `a` with the symmetrization of `g` have the same leading term. -/
private theorem lieInvariantsCenterEquiv_mul_sub_mem {i j : ℕ} {a : lieInvariants R L L}
    (ha : (a : SymmetricAlgebra R L) ∈ Algebra.wordFiltration (SymmetricAlgebra.ι R L) i)
    {g : lieInvariants R M M}
    (hg : (g : SymmetricAlgebra R M) ∈ Algebra.wordFiltration (SymmetricAlgebra.ι R M) j) :
    lieInvariantsCenterEquiv R M (parabolicInvariantsHom hAB q hq a * g) -
        parabolicCenterHom hAB q hq (lieInvariantsCenterEquiv R L a) *
          lieInvariantsCenterEquiv R M g ∈
      centerPBWFiltrationPrevious R M (i + j) := by
  have h₁ := pbwSymmetrizationMap_mul_sub_mem_pbwFiltrationPrevious R M
    (map_mem_wordFiltration (parabolicSymbolMap hAB q) ha) hg
  have h₂ := mul_mem_pbwFiltrationPrevious_left R M
    (mem_centerPBWFiltrationPrevious.1
      (parabolicCenterHom_lieInvariantsCenterEquiv_sub_mem hAB q hq ha))
    (pbwSymmetrizationMap_mem_pbwFiltration R M hg)
  rw [mem_centerPBWFiltrationPrevious]
  convert sub_mem h₁ h₂ using 1
  simp [sub_mul]

/-- The symmetrization of the component of degree `n` of `σ(a) g`, for `g` homogeneous, is a
multiple of the symmetrization of `g` up to PBW degree below `n`. -/
private theorem exists_lieInvariantsCenterEquiv_decompose_sub_mem (a : lieInvariants R L L)
    {g : lieInvariants R M M} {d : ℕ}
    (hg : (g : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M d) (n : ℕ) :
    ∃ b : Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L),
      lieInvariantsCenterEquiv R M
          (GradedAlgebra.proj 𝒜 n (parabolicInvariantsHom hAB q hq a * g)) -
        parabolicCenterHom hAB q hq b * lieInvariantsCenterEquiv R M g ∈
      centerPBWFiltrationPrevious R M n := by
  rcases le_or_gt d n with hd | hd
  · let b : lieInvariants R L L := ⟨_, decompose_mem_lieInvariants a.property (n - d)⟩
    refine ⟨lieInvariantsCenterEquiv R L b, ?_⟩
    have hb : GradedAlgebra.proj 𝒜 n (parabolicInvariantsHom hAB q hq a * g) =
        parabolicInvariantsHom hAB q hq b * g := Subtype.ext <| by
      rw [GradedAlgebra.proj_apply, Subalgebra.coe_decompose_grading, MulMemClass.coe_mul,
        DirectSum.coe_decompose_mul_of_right_mem_of_le _ hg hd]
      simp [b, _root_.SymmetricAlgebra.map_decompose]
    have h := lieInvariantsCenterEquiv_mul_sub_mem hAB q hq (a := b)
      (Algebra.range_pow_le_wordFiltration _ _ (SetLike.coe_mem _))
      (Algebra.range_pow_le_wordFiltration _ _ hg)
    rwa [← hb, Nat.sub_add_cancel hd] at h
  · refine ⟨0, ?_⟩
    have hb : GradedAlgebra.proj 𝒜 n (parabolicInvariantsHom hAB q hq a * g) = 0 := by
      refine Subtype.ext ?_
      rw [GradedAlgebra.proj_apply, Subalgebra.coe_decompose_grading, MulMemClass.coe_mul,
        DirectSum.coe_decompose_mul_of_right_mem_of_not_le _ hg hd.not_ge, ZeroMemClass.coe_zero]
    rw [hb]
    simp

/-- Let `T` be a set of homogeneous invariants and `p` a combination of elements of `T` with
coefficients `σ(a)`. A submodule over `Z(U(L))` which contains the symmetrizations of the elements
of `T` and the central elements of PBW degree below `n` contains the symmetrization of the component
of degree `n` of `σ(a) p`. -/
private theorem lieInvariantsCenterEquiv_component_mem {T : Set (lieInvariants R M M)}
    (hT : ∀ g ∈ T, ∃ d, (g : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M d) (n : ℕ) :
    let _ := (parabolicInvariantsHom hAB q hq).toAlgebra
    let _ := (parabolicCenterHom hAB q hq).toAlgebra
    let Y := Submodule.span (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L))
      (lieInvariantsCenterEquiv R M '' T)
    (∀ z ∈ centerPBWFiltrationPrevious R M n, z ∈ Y) →
      ∀ p ∈ Submodule.span (lieInvariants R L L) T, ∀ a : lieInvariants R L L,
        lieInvariantsCenterEquiv R M
          (GradedAlgebra.proj 𝒜 n (parabolicInvariantsHom hAB q hq a * p)) ∈ Y := by
  intro _ _ Y hprev p hp
  induction hp using Submodule.span_induction with
  | mem g hg =>
    intro a
    obtain ⟨d, hd⟩ := hT g hg
    obtain ⟨b, hb⟩ := exists_lieInvariantsCenterEquiv_decompose_sub_mem hAB q hq a hd n
    have h := add_mem (hprev _ hb)
      (Y.smul_mem b (Submodule.subset_span (Set.mem_image_of_mem _ hg)))
    rwa [Algebra.smul_def, AlgHom.algebraMap_toAlgebra_apply, sub_add_cancel] at h
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    rw [mul_add, map_add, map_add]
    exact add_mem (hx a) (hy a)
  | smul b x _ hx =>
    intro a
    rw [Algebra.smul_def, AlgHom.algebraMap_toAlgebra_apply, ← mul_assoc, ← map_mul]
    exact hx (a * b)

/-- **The relative Harish-Chandra homomorphism is finite if its associated graded map is.** Over a
`ℚ`-algebra, with `A` and `B` free, `Z(U(M))` is finite over `Z(U(L))` if `S(M)^M` is finite over
`S(L)^L`. -/
theorem finite_parabolicCenterHom (h : (parabolicInvariantsHom hAB q hq).Finite) :
    (parabolicCenterHom hAB q hq).Finite := by
  let _ := (parabolicInvariantsHom hAB q hq).toAlgebra
  let _ := (parabolicCenterHom hAB q hq).toAlgebra
  have : Module.Finite (lieInvariants R L L) (lieInvariants R M M) := by
    rwa [← RingHom.finite_algebraMap, RingHom.algebraMap_toAlgebra]
  -- finitely many homogeneous invariants generate the module of invariants
  obtain ⟨G, hG, hspan⟩ := GradedModule.exists_finset_homogeneous_span
    (B := lieInvariants R L L) 𝒜
  let T := Set.range fun p : G ↦ p.val.2
  have hT : T.Finite := Set.finite_range _
  have hhom : ∀ g ∈ T, ∃ d, (g : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M d := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, Subalgebra.mem_grading_iff _ _ |>.1 (hG _ p.property)⟩
  let Y := Submodule.span (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L))
    (lieInvariantsCenterEquiv R M '' T)
  suffices H : ∀ n, ∀ p : lieInvariants R M M,
      (p : SymmetricAlgebra R M) ∈ Algebra.wordFiltration (SymmetricAlgebra.ι R M) n →
        lieInvariantsCenterEquiv R M p ∈ Y by
    have : Module.Finite (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L))
        (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R M)) := by
      refine ⟨Submodule.fg_def.2 ⟨_, hT.image (lieInvariantsCenterEquiv R M), ?_⟩⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨n, hn⟩ := exists_mem_centerPBWFiltration R M z
      rw [← (lieInvariantsCenterEquiv R M).apply_symm_apply z] at hn ⊢
      exact H n _ (lieInvariantsCenterEquiv_mem_centerPBWFiltration_iff R M |>.1 hn)
    rwa [← RingHom.finite_algebraMap, RingHom.algebraMap_toAlgebra] at this
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  have hprev {z} (hz : z ∈ centerPBWFiltrationPrevious R M n) : z ∈ Y := by
    cases n with
    | zero =>
      rw [centerPBWFiltrationPrevious_zero, Submodule.mem_bot] at hz
      exact hz ▸ zero_mem Y
    | succ n =>
      rw [centerPBWFiltrationPrevious_succ] at hz
      rw [← (lieInvariantsCenterEquiv R M).apply_symm_apply z] at hz ⊢
      exact ih n n.lt_succ_self _ (lieInvariantsCenterEquiv_mem_centerPBWFiltration_iff R M |>.1 hz)
  intro p hp
  have h := pbwSymmetrizationMap_mem_pbwFiltrationPrevious R M
    (sub_decompose_mem_wordFiltrationPrevious hp)
  rw [← sub_add_cancel p (GradedAlgebra.proj 𝒜 n p), map_add]
  refine add_mem (hprev ?_) ?_
  · simpa [mem_centerPBWFiltrationPrevious] using h
  · simpa using lieInvariantsCenterEquiv_component_mem hAB q hq hhom n (fun _ hz ↦ hprev hz) p
      (hspan ▸ Submodule.mem_top) 1

end General

end UniversalEnvelopingAlgebra

open _root_.LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]

/-! ### The Harish-Chandra homomorphism of a graded Lie algebra -/

section Graded

variable {ℒ : ℤ → Submodule K L} [GradedLieAlgebra ℒ] {h : L}
  (hh : ∀ n : ℤ, ∀ x ∈ ℒ n, ⁅h, x⁆ = (n : K) • x)

include hh

/-- **The relative Harish-Chandra homomorphism is finite.** Let `𝔤` be a finite-dimensional
reductive Lie algebra over an algebraically closed field of characteristic zero, graded by `ℤ`
through the eigenvalues of a grading element, and let `𝔪` be the Levi factor of its parabolic
subalgebra of nonnegative degrees. Then `Z(U(𝔪))` is a finite module over `Z(U(𝔤))` through
`TauCeti.gradedCenterHom`. -/
theorem finite_gradedCenterHom [IsAlgClosed K] : (gradedCenterHom ℒ).Finite := by
  have := hasCentralRadical_gradedLevi hh
  have : HasUniqueDiv L := .of_isTorsionFree K L
  have hAB := isCompl_gradedNilradical_gradedOppositeParabolic ℒ
  rw [gradedCenterHom_def]
  refine UniversalEnvelopingAlgebra.finite_parabolicCenterHom _ _ _ ?_
  let p := UniversalEnvelopingAlgebra.parabolicSymbolMap hAB (gradedLeviProj ℒ)
  let σ := UniversalEnvelopingAlgebra.parabolicInvariantsHom hAB (gradedLeviProj ℒ)
    (exists_gradedLeviProj_eq ℒ)
  -- the Cartan subalgebra `z(𝔤) ⊕ H` of `𝔤` contains `h`, so it is a Cartan subalgebra of `𝔪`
  obtain ⟨H, _, hH⟩ := exists_isCartanSubalgebra_mem_of_isSemisimple_ad
    (isSemisimple_ad_derivedSeriesProj K L (isSemisimple_ad_of_forall_lie_eq_smul hh))
  have hS : H.comap (derivedSeriesProj K L) ≤ gradedLevi ℒ := fun x hx ↦
    (mem_gradedLevi_iff_lie_eq_zero hh).2 (LieSubalgebra.lie_eq_zero_of_mem
      (H := H.comap (derivedSeriesProj K L)) hH hx)
  have := LieSubalgebra.isCartanSubalgebra_comap_incl hS
  obtain ⟨θ, hθ, hcomp⟩ := exists_algHom_comp_reductiveCartanRestriction_eq H
    (((H.comap (derivedSeriesProj K L)).comap (gradedLevi ℒ).incl).map (derivedSeriesProj K _))
    hS (LieSubalgebra.comap_map_eq_self_of_ker_le_center _
      LieSubalgebra.IsCartanSubalgebra.self_normalizing (ker_derivedSeriesProj K _).le).ge p
      (fun m ↦ ⟨(m : L), parabolicSymbolMap_gradedLeviProj_coe ℒ m⟩)
      (parabolicSymbolMap_gradedLeviProj_lie ℒ)
  let H' := ((H.comap (derivedSeriesProj K L)).comap (gradedLevi ℒ).incl).map
    (derivedSeriesProj K (gradedLevi ℒ))
  let f := (reductiveCartanRestriction H').comp
    (SymmetricAlgebra.lieInvariants K (gradedLevi ℒ) (gradedLevi ℒ)).val
  have hfσ : f.comp σ = (θ.comp (reductiveCartanRestriction H)).comp
      (SymmetricAlgebra.lieInvariants K L L).val := by
    rw [hcomp]
    exact AlgHom.ext fun x ↦ congrArg (reductiveCartanRestriction H')
      (UniversalEnvelopingAlgebra.coe_parabolicInvariantsHom_apply hAB _ _ x)
  have hfin : (f.comp σ).Finite := by
    rw [hfσ, AlgHom.comp_assoc]
    exact (AlgHom.Finite.of_surjective θ hθ).comp
      H.finite_reductiveCartanRestriction_comp_val
  -- `S(𝔪)^𝔪` embeds into a finite module over the noetherian ring `S(𝔤)^𝔤`
  exact AlgHom.Finite.of_comp_finite_of_injective
    H'.reductiveCartanRestriction_comp_val_injective hfin

open _root_.TauCeti.UniversalEnvelopingAlgebra in
/-- **Finiteness under the centre passes to the Levi factor.** Let `𝔤` be a finite-dimensional
reductive Lie algebra over an algebraically closed field of characteristic zero, graded by `ℤ`
through the eigenvalues of a grading element. Let `r : V → W` be a linear map from a `𝔤`-module to
an `𝔪`-module which intertwines the actions of `𝔪` and kills `𝔫 V`. If `v` is
finite under `Z(U(𝔤))`, then `r v` is finite under `Z(U(𝔪))`. -/
theorem isCenterFinite_gradedLevi [IsAlgClosed K] {V W : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [AddCommGroup W] [Module K W]
    [LieRingModule (gradedLevi ℒ) W] [LieModule K (gradedLevi ℒ) W] {r : V →ₗ[K] W}
    (hr : ∀ x ∈ gradedNilradical ℒ, ∀ v, r ⁅x, v⁆ = 0)
    (hr' : ∀ (m : gradedLevi ℒ) (v : V), r ⁅(m : L), v⁆ = ⁅m, r v⁆) {v : V}
    (hv : IsCenterFinite K L v) : IsCenterFinite K (gradedLevi ℒ) (r v) :=
  hv.map_of_finite (finite_gradedCenterHom hh) r fun z ↦
    map_centralAction_eq_gradedCenterHom hh hr hr' z v

end Graded

end TauCeti
