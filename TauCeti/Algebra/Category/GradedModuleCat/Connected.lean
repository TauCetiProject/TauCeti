/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Free
import TauCeti.Algebra.Category.GradedModuleCat.Projective
import TauCeti.Algebra.Category.GradedModuleCat.Reduction
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.RingTheory.GradedAlgebra.PositivePart

/-!
# Graded projectives over a connected graded algebra are graded free

Let `k` be a field and `A` a `k`-algebra with a nonnegative grading `𝒜 : ℤ → Submodule k A`
which is **connected**: its degree-zero piece is the line `k · 1`. The algebra need not be
finite-dimensional; the polynomial ring `k[x]` with `x` in degree one is the motivating example.

Every finitely generated graded `A`-module `P` whose underlying module is projective is graded
free: `P ≅ ⨁ⱼ A{dⱼ}` for finitely many degrees `dⱼ`. Choose homogeneous elements of `P` whose
classes form a basis of `P / A₊P`; the free graded module on them maps to `P`, and since `A₊`
leaves only the scalars of `𝒜 0 = k · 1` (`TauCeti.exists_sub_algebraMap_mem_positivePart`), this
map is bijective modulo `A₊`. A graded map between bounded-below modules with projective target
that is bijective modulo `A₊` is an isomorphism
(`TauCeti.GradedModuleCat.isIso_of_bijective_positiveReduction`), and finitely generated graded
modules over a nonnegatively graded algebra are bounded below.

## Main results

* `TauCeti.GradedModuleCat.exists_nonempty_iso_free`: a finitely generated graded module with
  projective underlying module is graded free on finitely many shifted generators.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3, for graded
  Nakayama arguments and graded free modules.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory
open _root_.DirectSum

universe uk uA

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  (hneg : ∀ p < 0, 𝒜 p = ⊥) (h₀ : 𝒜 0 ≤ k ∙ (1 : A))

include hneg h₀

/-- Over a connected grading, the classes of a family generating a graded module `M` over `A`
span `M / A₊M` over `k`. -/
private theorem span_range_mk_eq_top {M : GradedModuleCat.{uA} 𝒜} {ι : Type*} (g : ι → M)
    (hg : Submodule.span A (Set.range g) = ⊤) :
    Submodule.span k (Set.range fun i => (Submodule.Quotient.mk (g i) :
      M ⧸ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  have hy : y ∈ Submodule.span A (Set.range g) := hg ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_positivePart hneg h₀ a
    -- modulo `A₊M`, the scalar `a` acts as `c`
    have hax : Submodule.mkQ _ (a • x) = c • Submodule.mkQ
        ((⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) x := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        ← algebraMap_smul A c x, ← sub_smul]
      exact Submodule.smul_mem_smul (positivePart_le_iff.2
        (fun p hp => le_iSup₂ (f := fun i (_ : 0 < i) => 𝒜 i) p hp) hc) Submodule.mem_top
    rw [hax]
    exact Submodule.smul_mem _ c hx

/-- Over a connected grading, the classes of the generators of a graded free module span its
reduction modulo `A₊`. -/
private theorem span_range_mk_freeGenerator_eq_top {I : Type uA} (d : I → ℤ) :
    Submodule.span k (Set.range fun j => (Submodule.Quotient.mk
      (GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) j) :
        GradedModuleCat.free 𝒜 d ⧸ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) •
          (⊤ : Submodule k (GradedModuleCat.free 𝒜 d)))) = ⊤ := by
  refine span_range_mk_eq_top hneg h₀ _ ?_
  let y : ∀ j, (GradedModuleCat.free 𝒜 d).grading.piece (d j) :=
    fun j => ⟨_, GradedModuleCat.freeGenerator_mem_free_piece j⟩
  -- the extension of the generators is the identity, which is surjective
  have hid : GradedModuleCat.freeLift y = 𝟙 _ :=
    GradedModuleCat.free_hom_ext fun j => GradedModuleCat.freeLift_generator y j
  refine (GradedModuleCat.freeLift_surjective_iff y).1 ?_
  rw [hid]
  exact Function.surjective_id

/-- **Finitely generated graded projectives over a connected graded algebra are graded free.**
If `A` is nonnegatively graded with degree-zero piece `k · 1`, a finitely generated graded module
`P` whose underlying module is projective is isomorphic to a graded free module `⨁ⱼ A{dⱼ}` on
finitely many generators. The generators are homogeneous lifts of a basis of `P / A₊P`. -/
theorem GradedModuleCat.exists_nonempty_iso_free (P : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A P] [Module.Projective A P] :
    ∃ (I : Type uA) (_ : Fintype I) (d : I → ℤ), Nonempty (P ≅ GradedModuleCat.free 𝒜 d) := by
  classical
  obtain ⟨G, hG, hspan⟩ := GradedModule.exists_finset_homogeneous_span (B := A) P.grading.piece
  let v : G → P ⧸ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k P) :=
    fun g => Submodule.Quotient.mk g.val.2
  have hv : Submodule.span k (Set.range v) = ⊤ :=
    span_range_mk_eq_top hneg h₀ (fun g : G => g.val.2) hspan
  obtain ⟨κ, a, ha, hspan', hli⟩ := exists_linearIndependent' k v
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let d : κ → ℤ := fun j => (a j).val.1
  let x : ∀ j, P.grading.piece (d j) := fun j => ⟨(a j).val.2, hG _ (a j).property⟩
  let f : GradedModuleCat.free 𝒜 d ⟶ P := GradedModuleCat.freeLift x
  -- the reduction of `f` sends the class of the `j`th generator to `v (a j)`
  have hgen (j : κ) : GradedModuleCat.positiveReduction f
      (Submodule.Quotient.mk (GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) j)) = v (a j) := by
    rw [GradedModuleCat.positiveReduction_mk]
    exact congrArg Submodule.Quotient.mk (GradedModuleCat.freeLift_generator x j)
  have hbij : Function.Bijective (GradedModuleCat.positiveReduction f) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
        (span_range_mk_freeGenerator_eq_top hneg h₀ d ▸ Submodule.mem_top (x := z))
      rw [LinearMap.mem_ker, map_sum] at hz
      simp only [map_smul, hgen] at hz
      have hc := Fintype.linearIndependent_iff.1 hli c hz
      simp [hc]
    · rw [← LinearMap.range_eq_top, eq_top_iff, ← hv, ← hspan', Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨_, hgen j⟩
  have : Module.Finite A (GradedModuleCat.free 𝒜 d) :=
    inferInstanceAs (Module.Finite A (⨁ _ : κ, A))
  -- finitely generated graded modules over a nonnegative grading are bounded below
  have := P.gradedSMul
  have := (GradedModuleCat.free 𝒜 d).gradedSMul
  obtain ⟨bF, hbF⟩ := InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg
    (G := (GradedModuleCat.free 𝒜 d).grading)
  obtain ⟨bP, hbP⟩ := InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg
    (G := P.grading)
  have : IsIso f := GradedModuleCat.isIso_of_bijective_positiveReduction hbF hbP f hbij
  exact ⟨κ, inferInstance, d, ⟨(asIso f).symm⟩⟩

end TauCeti
