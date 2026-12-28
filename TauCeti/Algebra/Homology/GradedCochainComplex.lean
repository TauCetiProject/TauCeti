/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Category.ModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.ULift
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import TauCeti.Algebra.Homology.HomotopyCategory.HomComplex.Basic
import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# The cochain complex of a family of submodules with a differential

A `ℤ`-indexed family `ℳ` of submodules of an `R`-module `M`, together with an `R`-linear
endomorphism `dM` which carries `ℳ p` into `ℳ (p + 1)` and squares to zero on each `ℳ p`,
assembles into a cochain complex of `R`-modules: the degree-`p` term is the submodule `ℳ p` and
the differential is the restriction of `dM`.  This file performs that assembly.  No decomposition
or exhaustiveness hypothesis on `ℳ` is required, and the differential is not assumed to come
from a module action.

In practice `ℳ` is the internal grading in which the differential graded algebras and modules of
`TauCeti.Algebra.Homology.DG` store their structure, because a product or an action is easier to
write on one carrier than on a family of summands.  Statements which compare such an object with
a genuine complex — quasi-isomorphisms, Hom complexes, cohomology computed by Mathlib's
homological algebra — need the complex on the other side, and that is what this construction
supplies: it serves the underlying complex of a DG algebra and of a DG module on either side.

## Main definitions

* `TauCeti.gradedCochainComplex`: the cochain complex whose degree-`p` term is the submodule
  `ℳ p` and whose differential is the restriction of `dM`.
* `TauCeti.gradedCochainComplexXEquiv`: its degree-`p` term identified with `ℳ p`.
* `TauCeti.gradedCochainComplexHomOfMem`: degreewise maps from a cochain complex into
  `gradedCochainComplex`, given by linear maps into `M` and shifting the degree by a constant.
* `TauCeti.gradedCochainComplexInclusion`: the cochain map induced by inclusions of grading
  submodules preserved by the same ambient differential.
* `TauCeti.gradedCochainComplexHom`: the cochain map induced by a degree-preserving linear map
  commuting with the differentials, between carriers in one universe.
* `TauCeti.gradedCochainComplexIsoOfEquiv`: the isomorphism of complexes induced by a
  degree-preserving linear equivalence that commutes with the differentials.
* `TauCeti.gradedCochainComplexHomotopy`: the homotopy induced by a linear map `k` of degree `-1`
  with `f = dN ∘ k + k ∘ dM + g` on homogeneous elements.
* `TauCeti.gradedCochainComplexLift`: the same complex with its terms lifted to a larger
  module universe.
* `TauCeti.gradedCochainComplexLiftHom`: the lift of `TauCeti.gradedCochainComplexHom` for carriers
  in the same universe.
* `TauCeti.gradedCochainComplexMap`: the induced map in a common module universe for carriers
  that may lie in different universes.

## Implementation notes

The component, differential, and element-level differential lemmas below are the intended public
interface to `gradedCochainComplex`.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uM uExtra

variable {R : Type uR} {M : Type uM} [Ring R] [AddCommGroup M] [Module R M]

/-- The cochain complex of `R`-modules assembled from a `ℤ`-indexed family `ℳ` of submodules of
`M` and an `R`-linear endomorphism `dM` carrying `ℳ p` into `ℳ (p + 1)` and square-zero on
each `ℳ p`. -/
def gradedCochainComplex (ℳ : ℤ → Submodule R M) (dM : M →ₗ[R] M)
    (hdeg : LinearMap.IsHomogeneous dM ℳ ℳ 1) (hsq : ∀ p (x : ℳ p), dM (dM x) = 0) :
    CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (fun p ↦ ModuleCat.of R (ℳ p))
    (fun p ↦ ModuleCat.ofHom (dM.restrict (p := ℳ p) (q := ℳ (p + 1))
      fun _ hx ↦ hdeg.map_mem hx))
    fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (hsq p x))

variable {ℳ : ℤ → Submodule R M} {dM : M →ₗ[R] M}
  {hdeg : LinearMap.IsHomogeneous dM ℳ ℳ 1} {hsq : ∀ p (x : ℳ p), dM (dM x) = 0}

@[simp]
theorem gradedCochainComplex_X (p : ℤ) :
    (gradedCochainComplex ℳ dM hdeg hsq).X p = ModuleCat.of R (ℳ p) :=
  (rfl)

private theorem gradedCochainComplex_X_proof_eq_rfl (p : ℤ) :
    gradedCochainComplex_X (hdeg := hdeg) (hsq := hsq) p = rfl :=
  Subsingleton.elim _ _

@[simp]
theorem gradedCochainComplex_d (p : ℤ) :
    (gradedCochainComplex ℳ dM hdeg hsq).d p (p + 1) =
      eqToHom (gradedCochainComplex_X (hdeg := hdeg) (hsq := hsq) p) ≫
        ModuleCat.ofHom
          (dM.restrict (p := ℳ p) (q := ℳ (p + 1)) fun _ hx ↦ hdeg.map_mem hx) ≫
            eqToHom (gradedCochainComplex_X (hdeg := hdeg) (hsq := hsq) (p + 1)).symm := by
  rw [gradedCochainComplex_X_proof_eq_rfl, gradedCochainComplex_X_proof_eq_rfl]
  unfold gradedCochainComplex
  simp only [CochainComplex.of_d, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The differential of `gradedCochainComplex` on an element. This is intentionally not a simp
lemma: `gradedCochainComplex_d` already simplifies its left-hand side, so registering both rules
would fail the `simpNF` linter. -/
theorem gradedCochainComplex_d_apply (p : ℤ) (x : ℳ p) :
    eqToHom (gradedCochainComplex_X (hdeg := hdeg) (hsq := hsq) (p + 1))
        ((gradedCochainComplex ℳ dM hdeg hsq).d p (p + 1)
          (eqToHom (gradedCochainComplex_X (hdeg := hdeg) (hsq := hsq) p).symm x)) =
      (⟨dM x, hdeg.map_mem x.property⟩ : ℳ (p + 1)) :=
  by
    rw [gradedCochainComplex_d]
    rw [gradedCochainComplex_X_proof_eq_rfl, gradedCochainComplex_X_proof_eq_rfl]
    rfl

/-- The degree-`p` term of `gradedCochainComplex` is the submodule `ℳ p`, as a linear
equivalence. -/
noncomputable def gradedCochainComplexXEquiv (p : ℤ) :
    (gradedCochainComplex ℳ dM hdeg hsq).X p ≃ₗ[R] ℳ p :=
  (eqToIso (gradedCochainComplex_X p)).toLinearEquiv

/-- The forward map of `gradedCochainComplexXEquiv` is the canonical equality transport. -/
theorem gradedCochainComplexXEquiv_apply (p : ℤ)
    (x : (gradedCochainComplex ℳ dM hdeg hsq).X p) :
    gradedCochainComplexXEquiv p x = eqToHom (gradedCochainComplex_X p) x := (rfl)

/-- The inverse map of `gradedCochainComplexXEquiv` is the inverse equality transport. -/
theorem gradedCochainComplexXEquiv_symm_apply (p : ℤ) (x : ℳ p) :
    (gradedCochainComplexXEquiv (dM := dM) (hdeg := hdeg) (hsq := hsq) p).symm x =
      eqToHom (gradedCochainComplex_X (dM := dM) (hdeg := hdeg) (hsq := hsq) p).symm x :=
  (rfl)

/-- The degree-`p` term of `gradedCochainComplex` is zero when `ℳ p` is. -/
theorem subsingleton_gradedCochainComplex_X {p : ℤ} (hp : ℳ p = ⊥) :
    Subsingleton ((gradedCochainComplex ℳ dM hdeg hsq).X p) :=
  subsingleton_of_forall_eq 0 fun x ↦ (gradedCochainComplexXEquiv p).injective <| by
    rw [map_zero, Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact (Submodule.mem_bot R).1 (hp.le (gradedCochainComplexXEquiv p x).property)

/-- Under `gradedCochainComplexXEquiv`, the differential of `gradedCochainComplex` is `dM`. -/
theorem gradedCochainComplexXEquiv_d (p : ℤ) (x : (gradedCochainComplex ℳ dM hdeg hsq).X p) :
    (gradedCochainComplexXEquiv (p + 1)
        (((gradedCochainComplex ℳ dM hdeg hsq).d p (p + 1)).hom x) : M) =
      dM (gradedCochainComplexXEquiv p x) := by
  have key := gradedCochainComplex_d_apply (hdeg := hdeg) (hsq := hsq) p
    (gradedCochainComplexXEquiv p x)
  -- `gradedCochainComplexXEquiv` is the `eqToHom` of `gradedCochainComplex_X`, whose inverse
  -- cancels it.
  rw [show (eqToHom (gradedCochainComplex_X p).symm) (gradedCochainComplexXEquiv p x) = x from
    (eqToIso (gradedCochainComplex_X (hdeg := hdeg) (hsq := hsq) p)).hom_inv_id_apply x] at key
  exact congrArg Subtype.val key

/-- The differential of `gradedCochainComplex` between any two consecutive degrees is `dM`,
under `gradedCochainComplexXEquiv`. -/
theorem gradedCochainComplexXEquiv_d_of_add_one_eq {p q : ℤ} (hpq : p + 1 = q)
    (x : (gradedCochainComplex ℳ dM hdeg hsq).X p) :
    (gradedCochainComplexXEquiv q (((gradedCochainComplex ℳ dM hdeg hsq).d p q).hom x) : M) =
      dM (gradedCochainComplexXEquiv p x) := by
  subst hpq
  exact gradedCochainComplexXEquiv_d p x

/-- Under `gradedCochainComplexXEquiv`, an equation `d x = y` between consecutive terms of
`gradedCochainComplex` is the equation `dM x = y` in `M`. -/
theorem gradedCochainComplex_d_eq_iff {p q : ℤ} (hpq : p + 1 = q)
    (x : (gradedCochainComplex ℳ dM hdeg hsq).X p) (y : (gradedCochainComplex ℳ dM hdeg hsq).X q) :
    ((gradedCochainComplex ℳ dM hdeg hsq).d p q).hom x = y ↔
      dM (gradedCochainComplexXEquiv p x) = (gradedCochainComplexXEquiv q y : M) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (gradedCochainComplexXEquiv q).injective (Subtype.ext ?_)⟩
  · rw [← h, gradedCochainComplexXEquiv_d_of_add_one_eq hpq]
  · rw [gradedCochainComplexXEquiv_d_of_add_one_eq hpq]
    exact h

/-- Under `gradedCochainComplexXEquiv`, `x` is a cocycle of `gradedCochainComplex` exactly when
`dM x = 0` in `M`. -/
theorem gradedCochainComplex_d_eq_zero_iff {p q : ℤ} (hpq : p + 1 = q)
    (x : (gradedCochainComplex ℳ dM hdeg hsq).X p) :
    ((gradedCochainComplex ℳ dM hdeg hsq).d p q).hom x = 0 ↔
      dM (gradedCochainComplexXEquiv p x) = 0 := by
  rw [gradedCochainComplex_d_eq_iff hpq, map_zero, Submodule.coe_zero]

/-- When `dM` is zero, so are all the differentials of `gradedCochainComplex`. -/
theorem gradedCochainComplex_d_eq_zero_of_eq_zero (hdM : dM = 0) (p q : ℤ) :
    (gradedCochainComplex ℳ dM hdeg hsq).d p q = 0 := by
  by_cases hpq : p + 1 = q
  · ext x
    exact (gradedCochainComplex_d_eq_zero_iff hpq x).2 (by simp [hdM])
  · exact (gradedCochainComplex ℳ dM hdeg hsq).shape p q hpq

/-- A term `x` of degree `q` of `gradedCochainComplex` is a boundary as soon as its element of `M`
is `dM v` for some `v : M`, homogeneous or not: when `ℳ` is a decomposition, the component of `v`
of degree `p` is then a preimage. -/
theorem mem_range_gradedCochainComplex_d_of_eq [DirectSum.Decomposition ℳ] {p q : ℤ}
    (hpq : p + 1 = q) (x : (gradedCochainComplex ℳ dM hdeg hsq).X q) {v : M}
    (hv : dM v = gradedCochainComplexXEquiv q x) :
    x ∈ LinearMap.range ((gradedCochainComplex ℳ dM hdeg hsq).d p q).hom := by
  subst hpq
  refine ⟨(gradedCochainComplexXEquiv p).symm ⟨_, SetLike.coe_mem (DirectSum.decompose ℳ v p)⟩,
    (gradedCochainComplexXEquiv (p + 1)).injective (Subtype.ext ?_)⟩
  rw [gradedCochainComplexXEquiv_d, LinearEquiv.apply_symm_apply, hdeg.map_decompose, hv,
    DirectSum.decompose_of_mem_same _ (SetLike.coe_mem _)]

section HomOfMem

-- Linear maps `g i` from the terms of a cochain complex `C` to `M`, landing in `ℳ j` when
-- `i + a = j`.
variable {C : CochainComplex (ModuleCat.{uM} R) ℤ} {a : ℤ} (g : ∀ i, C.X i →ₗ[R] M)
  (hg : ∀ {i j : ℤ}, i + a = j → ∀ x, g i x ∈ ℳ j)

/-- **Degreewise maps into `gradedCochainComplex`, with an offset.** Given linear maps `g i` from
the terms of a cochain complex `C` to `M`, whose values on the term of degree `i` lie in `ℳ j` when
`i + a = j`, the map from the term of degree `i` of `C` to the term of degree `j` of
`gradedCochainComplex`: `g i` when `i + a = j`, and zero otherwise. With
`CochainComplex.homologyIsoOfOffsetInt` it compares cohomology in degrees shifted by `a`. -/
noncomputable def gradedCochainComplexHomOfMem (i j : ℤ) :
    C.X i ⟶ (gradedCochainComplex ℳ dM hdeg hsq).X j :=
  ModuleCat.ofHom <| if hij : i + a = j then
      (gradedCochainComplexXEquiv (hdeg := hdeg) (hsq := hsq) j).symm.toLinearMap ∘ₗ
        (g i).codRestrict _ (hg hij)
    else 0

/-- When `i + a = j`, the degreewise map `gradedCochainComplexHomOfMem` is `g i`, read through
`gradedCochainComplexXEquiv`. -/
theorem gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem {i j : ℤ} (hij : i + a = j)
    (x : C.X i) :
    (gradedCochainComplexXEquiv (hdeg := hdeg) (hsq := hsq) j
        ((gradedCochainComplexHomOfMem g hg i j).hom x) : M) =
      g i x := by
  simp only [gradedCochainComplexHomOfMem, dite_eq_left hij]
  exact congrArg Subtype.val ((gradedCochainComplexXEquiv j).apply_symm_apply _)

/-- Outside the degrees `i + a = j`, the degreewise map `gradedCochainComplexHomOfMem` is zero. -/
theorem gradedCochainComplexHomOfMem_eq_zero {i j : ℤ} (hij : i + a ≠ j) :
    gradedCochainComplexHomOfMem (hdeg := hdeg) (hsq := hsq) g hg i j = 0 := by
  rw [gradedCochainComplexHomOfMem, dite_eq_right hij]
  exact ModuleCat.ofHom_zero

/-- **The degreewise maps `gradedCochainComplexHomOfMem` commute with the differentials** when the
maps `g i` carry the differential of `C` to `dM`. -/
theorem d_comp_gradedCochainComplexHomOfMem
    (hd : ∀ i x, g (i + 1) ((C.d i (i + 1)).hom x) = dM (g i x))
    {i i' j j' : ℤ} (hi : i + 1 = i') (hj : j + 1 = j') :
    C.d i i' ≫ gradedCochainComplexHomOfMem (hdeg := hdeg) (hsq := hsq) g hg i' j' =
      gradedCochainComplexHomOfMem g hg i j ≫ (gradedCochainComplex ℳ dM hdeg hsq).d j j' := by
  subst hi hj
  by_cases hij : i + a = j
  · ext x : 2
    refine (gradedCochainComplexXEquiv (j + 1)).injective (Subtype.ext ?_)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      gradedCochainComplexXEquiv_d,
      gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem g hg hij,
      gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem g hg (by omega), hd]
  · rw [gradedCochainComplexHomOfMem_eq_zero g hg hij,
      gradedCochainComplexHomOfMem_eq_zero g hg (by omega), Limits.comp_zero, Limits.zero_comp]

/-- **The degreewise maps `gradedCochainComplexHomOfMem` are isomorphisms when `i + a = j`**,
provided each `g i` is injective and, for `i + a = j`, every element of `ℳ j` is a value of
`g i`. -/
theorem isIso_gradedCochainComplexHomOfMem (hinj : ∀ i, Function.Injective (g i))
    (hsurj : ∀ {i j : ℤ}, i + a = j → ∀ c ∈ ℳ j, ∃ x, g i x = c) {i j : ℤ} (hij : i + a = j) :
    IsIso (gradedCochainComplexHomOfMem (hdeg := hdeg) (hsq := hsq) g hg i j) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy ↦ hinj i ?_, fun z ↦ ?_⟩
  · rw [← gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem g hg hij,
      ← gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem g hg hij]
    exact congrArg (fun z ↦ (gradedCochainComplexXEquiv j z : M)) hxy
  · obtain ⟨x, hx⟩ := hsurj hij _ (gradedCochainComplexXEquiv j z).property
    refine ⟨x, (gradedCochainComplexXEquiv j).injective (Subtype.ext ?_)⟩
    rw [gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem g hg hij, hx]

end HomOfMem

section Hom

variable {N : Type uM} [AddCommGroup N] [Module R N]
  {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
  {hdegN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1}
  {hsqN : ∀ p (x : 𝒩 p), dN (dN x) = 0}

/-- A degree-preserving linear map commuting with the differentials induces a cochain map
between the graded cochain complexes, when both carriers live in the same universe. -/
noncomputable def gradedCochainComplexHom (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x)) :
    gradedCochainComplex ℳ dM hdeg hsq ⟶ gradedCochainComplex 𝒩 dN hdegN hsqN :=
  CochainComplex.ofHom
    (fun p ↦ ModuleCat.ofHom (f.restrict fun _ hx ↦ by simpa only [add_zero] using hf.map_mem hx))
    (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      -- Unfolding exposes the restricted differentials of `CochainComplex.of`; the complex
      -- terms are the grading submodules themselves, so both sides are ambient values.
      dsimp [gradedCochainComplex, ModuleCat.hom_comp, LinearMap.comp_apply]
      simp only [CochainComplex.of_d]
      exact (hcomm p (gradedCochainComplexXEquiv p x)).symm)

/-- On a homogeneous element, the induced cochain map is the original linear map. -/
@[simp]
theorem gradedCochainComplexHom_f_apply (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x)) (p : ℤ)
    (x : ℳ p) :
    (eqToHom (gradedCochainComplex_X (hdeg := hdegN) (hsq := hsqN) p)
      ((gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq) f hf hcomm).f p
        (eqToHom (gradedCochainComplex_X (hdeg := hdeg) (hsq := hsq) p).symm x)) : N) = f x := by
  rw [gradedCochainComplex_X_proof_eq_rfl, gradedCochainComplex_X_proof_eq_rfl]
  -- Both transports are now `eqToHom rfl`, and the component of `CochainComplex.ofHom` is the
  -- restriction of `f`, so both sides are the same ambient value.
  rfl

/-- Under `gradedCochainComplexXEquiv`, the induced cochain map is the original linear map. -/
@[simp]
theorem gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x)) (p : ℤ)
    (x : (gradedCochainComplex ℳ dM hdeg hsq).X p) :
    (gradedCochainComplexXEquiv p
      (((gradedCochainComplexHom (hdegN := hdegN) (hsqN := hsqN) f hf hcomm).f p).hom x) : N) =
      f (gradedCochainComplexXEquiv p x) :=
  -- The complex terms are the grading submodules and each component is the restriction of `f`,
  -- so both sides are the same ambient value; there is no rewrite rule for `CochainComplex.ofHom`
  -- components across the `eqToIso` in `gradedCochainComplexXEquiv`.
  (rfl)

/-- Two cochain maps between graded cochain complexes agree when they agree on homogeneous
elements. -/
theorem gradedCochainComplex_hom_ext
    {φ ψ : gradedCochainComplex ℳ dM hdeg hsq ⟶ gradedCochainComplex 𝒩 dN hdegN hsqN}
    (h : ∀ p (x : (gradedCochainComplex ℳ dM hdeg hsq).X p),
      (gradedCochainComplexXEquiv p ((φ.f p).hom x) : N) =
        gradedCochainComplexXEquiv p ((ψ.f p).hom x)) : φ = ψ := by
  ext p x
  exact (gradedCochainComplexXEquiv p).injective (Subtype.ext (h p x))

/-- A degree-preserving linear equivalence commuting with the differentials induces an
isomorphism of graded cochain complexes. -/
noncomputable def gradedCochainComplexIsoOfEquiv (e : M ≃ₗ[R] N)
    (he : LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0)
    (hi : LinearMap.IsHomogeneous e.symm.toLinearMap 𝒩 ℳ 0)
    (hd : ∀ p (x : ℳ p), dN (e x) = e (dM x)) :
    gradedCochainComplex ℳ dM hdeg hsq ≅ gradedCochainComplex 𝒩 dN hdegN hsqN := by
  have hdi (p : ℤ) (x : 𝒩 p) : dM (e.symm x) = e.symm (dN x) := by
    have hx : e.symm x ∈ ℳ p := by
      simpa only [add_zero, LinearEquiv.coe_toLinearMap] using hi.map_mem x.property
    have h := hd p ⟨e.symm x, hx⟩
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h, LinearEquiv.symm_apply_apply]
  let f := gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq)
    (hdegN := hdegN) (hsqN := hsqN) e.toLinearMap he hd
  let g := gradedCochainComplexHom (hdeg := hdegN) (hsq := hsqN)
    (hdegN := hdeg) (hsqN := hsq) e.symm.toLinearMap hi hdi
  exact {
    hom := f
    inv := g
    hom_inv_id := by
      apply gradedCochainComplex_hom_ext
      intro p x
      simp only [f, g, HomologicalComplex.comp_f, ModuleCat.hom_comp,
        LinearMap.comp_apply, gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
    inv_hom_id := by
      apply gradedCochainComplex_hom_ext
      intro p x
      simp only [f, g, HomologicalComplex.comp_f, ModuleCat.hom_comp,
        LinearMap.comp_apply, gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] }

/-- The forward map of `gradedCochainComplexIsoOfEquiv` evaluates by the linear equivalence. -/
@[simp]
theorem gradedCochainComplexXEquiv_gradedCochainComplexIsoOfEquiv_hom_f_apply
    (e : M ≃ₗ[R] N) (he : LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0)
    (hi : LinearMap.IsHomogeneous e.symm.toLinearMap 𝒩 ℳ 0)
    (hd : ∀ p (x : ℳ p), dN (e x) = e (dM x)) (p : ℤ)
    (x : (gradedCochainComplex ℳ dM hdeg hsq).X p) :
    (gradedCochainComplexXEquiv p
      (((gradedCochainComplexIsoOfEquiv (hdegN := hdegN) (hsqN := hsqN) e he hi hd).hom.f p).hom
        x) : N) = e (gradedCochainComplexXEquiv p x) := by
  -- The forward map is `gradedCochainComplexHom` of `e`.
  unfold gradedCochainComplexIsoOfEquiv
  dsimp only
  exact gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ p x

/-- The inverse map of `gradedCochainComplexIsoOfEquiv` evaluates by the inverse equivalence. -/
@[simp]
theorem gradedCochainComplexXEquiv_gradedCochainComplexIsoOfEquiv_inv_f_apply
    (e : M ≃ₗ[R] N) (he : LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0)
    (hi : LinearMap.IsHomogeneous e.symm.toLinearMap 𝒩 ℳ 0)
    (hd : ∀ p (x : ℳ p), dN (e x) = e (dM x)) (p : ℤ)
    (x : (gradedCochainComplex 𝒩 dN hdegN hsqN).X p) :
    (gradedCochainComplexXEquiv p
      (((gradedCochainComplexIsoOfEquiv (hdeg := hdeg) (hsq := hsq) e he hi hd).inv.f p).hom
        x) : M) = e.symm (gradedCochainComplexXEquiv p x) := by
  -- The inverse map is `gradedCochainComplexHom` of `e.symm`.
  unfold gradedCochainComplexIsoOfEquiv
  dsimp only
  exact gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ p x

/-- The cochain map induced by the identity is the identity. -/
@[simp]
theorem gradedCochainComplexHom_id :
    gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq) (hdegN := hdeg) (hsqN := hsq)
      (LinearMap.id : M →ₗ[R] M) (LinearMap.isHomogeneous_id ℳ) (fun _ _ ↦ rfl) = 𝟙 _ :=
  gradedCochainComplex_hom_ext fun _ _ ↦ by
    simp only [gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply, LinearMap.id_apply,
      HomologicalComplex.id_f, ModuleCat.hom_id]

/-- Cochain maps induced by linear maps preserve composition. -/
theorem gradedCochainComplexHom_comp {P : Type uM} [AddCommGroup P] [Module R P]
    {𝒦 : ℤ → Submodule R P} {dP : P →ₗ[R] P} {hdegP : LinearMap.IsHomogeneous dP 𝒦 𝒦 1}
    {hsqP : ∀ p (x : 𝒦 p), dP (dP x) = 0} (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hg : LinearMap.IsHomogeneous g 𝒩 𝒦 0)
    (hcommf : ∀ p (x : ℳ p), dN (f x) = f (dM x)) (hcommg : ∀ p (x : 𝒩 p), dP (g x) = g (dN x)) :
    gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq) (hdegN := hdegP) (hsqN := hsqP)
      (g ∘ₗ f) (by simpa only [add_zero] using hg.comp hf)
      (fun p x ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply,
          hcommg p ⟨f x, by simpa only [add_zero] using hf.map_mem x.property⟩, hcommf p x]) =
      gradedCochainComplexHom (hdegN := hdegN) (hsqN := hsqN) f hf hcommf ≫
        gradedCochainComplexHom g hg hcommg :=
  gradedCochainComplex_hom_ext fun _ _ ↦ by
    simp only [gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply, LinearMap.comp_apply,
      HomologicalComplex.comp_f, ModuleCat.hom_comp]

/-- The degree `-1` cochain whose components are the restrictions of a linear map `k` of
degree `-1`. -/
private noncomputable def gradedCochainComplexCochain (k : M →ₗ[R] N)
    (hk : LinearMap.IsHomogeneous k ℳ 𝒩 (-1)) :
    CochainComplex.HomComplex.Cochain (gradedCochainComplex ℳ dM hdeg hsq)
      (gradedCochainComplex 𝒩 dN hdegN hsqN) (-1) :=
  CochainComplex.HomComplex.Cochain.mk fun _ _ hpq ↦
    ModuleCat.ofHom (k.restrict fun _ hx ↦ hpq ▸ hk.map_mem hx)

private theorem gradedCochainComplexCochain_v_apply (k : M →ₗ[R] N)
    (hk : LinearMap.IsHomogeneous k ℳ 𝒩 (-1)) (p q : ℤ) (hpq : p + -1 = q)
    (x : (gradedCochainComplex ℳ dM hdeg hsq).X p) :
    (gradedCochainComplexXEquiv q
      (((gradedCochainComplexCochain (hdegN := hdegN) (hsqN := hsqN) k hk).v p q hpq).hom x) :
        N) = k (gradedCochainComplexXEquiv p x) :=
  -- The complex terms are the grading submodules, and each component of the cochain is the
  -- restriction of `k`; rewriting with `Cochain.mk_v` would produce an ill-typed motive.
  (rfl)

/-- A linear map `k` of degree `-1` with `f = dN ∘ k + k ∘ dM + g` on homogeneous elements is a
homotopy between the cochain maps induced by `f` and `g`. -/
noncomputable def gradedCochainComplexHomotopy {f g : M →ₗ[R] N}
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hg : LinearMap.IsHomogeneous g ℳ 𝒩 0)
    (hcommf : ∀ p (x : ℳ p), dN (f x) = f (dM x)) (hcommg : ∀ p (x : ℳ p), dN (g x) = g (dM x))
    (k : M →ₗ[R] N)
    (hk : LinearMap.IsHomogeneous k ℳ 𝒩 (-1))
    (hfg : ∀ p (x : ℳ p), f x = dN (k x) + k (dM x) + g x) :
    Homotopy (gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq) (hdegN := hdegN)
      (hsqN := hsqN) f hf hcommf) (gradedCochainComplexHom g hg hcommg) :=
  (CochainComplex.HomComplex.Cochain.equivHomotopy _ _).symm
    ⟨gradedCochainComplexCochain k hk, by
      refine CochainComplex.HomComplex.Cochain.ext₀ _ _ fun p ↦ ?_
      rw [CochainComplex.HomComplex.Cochain.add_v,
        CochainComplex.HomComplex.δ_v (-1) 0 (neg_add_cancel 1) _ p p (add_zero p) (p - 1)
          (p + 1) rfl rfl]
      ext x
      apply (gradedCochainComplexXEquiv p).injective
      apply Subtype.ext
      simp only [CochainComplex.HomComplex.Cochain.ofHom_v, Int.negOnePow_zero, one_smul,
        ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
        map_add, Submodule.coe_add, gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply]
      rw [gradedCochainComplexXEquiv_d_of_add_one_eq (sub_add_cancel p 1),
        gradedCochainComplexCochain_v_apply, gradedCochainComplexCochain_v_apply,
        gradedCochainComplexXEquiv_d_of_add_one_eq rfl]
      simpa only [add_assoc] using hfg p (gradedCochainComplexXEquiv p x)⟩

/-- Under `gradedCochainComplexXEquiv`, the components of the homotopy induced by `k` are `k`. -/
theorem gradedCochainComplexXEquiv_gradedCochainComplexHomotopy_hom_apply {f g : M →ₗ[R] N}
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hg : LinearMap.IsHomogeneous g ℳ 𝒩 0)
    (hcommf : ∀ p (x : ℳ p), dN (f x) = f (dM x)) (hcommg : ∀ p (x : ℳ p), dN (g x) = g (dM x))
    (k : M →ₗ[R] N)
    (hk : LinearMap.IsHomogeneous k ℳ 𝒩 (-1))
    (hfg : ∀ p (x : ℳ p), f x = dN (k x) + k (dM x) + g x) (p q : ℤ)
    (hpq : p + -1 = q) (x : (gradedCochainComplex ℳ dM hdeg hsq).X p) :
    (gradedCochainComplexXEquiv q
      (((gradedCochainComplexHomotopy (hdegN := hdegN) (hsqN := hsqN) hf hg hcommf hcommg k hk
        hfg).hom p q).hom x) : N) = k (gradedCochainComplexXEquiv p x) := by
  rw [gradedCochainComplexHomotopy, equivHomotopy_symm_hom _ p q hpq]
  exact gradedCochainComplexCochain_v_apply k hk p q hpq x

/-- On a homogeneous element, the components of the homotopy induced by `k` are `k`. -/
theorem gradedCochainComplexHomotopy_hom_apply {f g : M →ₗ[R] N}
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hg : LinearMap.IsHomogeneous g ℳ 𝒩 0)
    (hcommf : ∀ p (x : ℳ p), dN (f x) = f (dM x)) (hcommg : ∀ p (x : ℳ p), dN (g x) = g (dM x))
    (k : M →ₗ[R] N)
    (hk : LinearMap.IsHomogeneous k ℳ 𝒩 (-1))
    (hfg : ∀ p (x : ℳ p), f x = dN (k x) + k (dM x) + g x) (p q : ℤ)
    (hpq : p + -1 = q) (x : ℳ p) :
    (eqToHom (gradedCochainComplex_X (hdeg := hdegN) (hsq := hsqN) q)
      ((gradedCochainComplexHomotopy (hdeg := hdeg) (hsq := hsq) hf hg hcommf hcommg k hk
        hfg).hom p q (eqToHom (gradedCochainComplex_X (hdeg := hdeg) (hsq := hsq) p).symm x)) :
        N) = k x := by
  rw [gradedCochainComplex_X_proof_eq_rfl, gradedCochainComplex_X_proof_eq_rfl]
  exact gradedCochainComplexXEquiv_gradedCochainComplexHomotopy_hom_apply hf hg hcommf hcommg k
    hk hfg p q hpq x

end Hom

section Inclusion

variable {𝒩 : ℤ → Submodule R M}
  {hdegN : LinearMap.IsHomogeneous dM 𝒩 𝒩 1}
  {hsqN : ∀ p (x : 𝒩 p), dM (dM x) = 0}

/-- Degreewise inclusions of grading submodules induce a cochain map when both complexes
use the same ambient differential. -/
noncomputable def gradedCochainComplexInclusion (h : ∀ n, ℳ n ≤ 𝒩 n) :
    gradedCochainComplex ℳ dM hdeg hsq ⟶ gradedCochainComplex 𝒩 dM hdegN hsqN :=
  gradedCochainComplexHom LinearMap.id (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    simpa only [add_zero, LinearMap.id_apply] using h _ hx) fun _ _ ↦ rfl

/-- The cochain inclusion preserves the underlying homogeneous element. -/
@[simp]
theorem gradedCochainComplexInclusion_apply (h : ∀ n, ℳ n ≤ 𝒩 n) (n : ℤ)
    (x : (gradedCochainComplex ℳ dM hdeg hsq).X n) :
    (gradedCochainComplexXEquiv (hdeg := hdegN) (hsq := hsqN) n
      (((gradedCochainComplexInclusion (hdeg := hdeg) (hsq := hsq)
        (hdegN := hdegN) (hsqN := hsqN) h).f n).hom x) : M) =
      gradedCochainComplexXEquiv (hdeg := hdeg) (hsq := hsq) n x :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n x

/-- The cochain inclusion of a family of grading submodules into itself is the identity. -/
@[simp]
theorem gradedCochainComplexInclusion_refl :
    gradedCochainComplexInclusion (hdeg := hdeg) (hsq := hsq) (hdegN := hdeg) (hsqN := hsq)
      (fun n ↦ le_refl (ℳ n)) = 𝟙 _ :=
  gradedCochainComplex_hom_ext fun _ _ ↦ by
    simp only [gradedCochainComplexInclusion_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
      LinearMap.id_apply]

/-- Cochain inclusions of grading submodules compose. -/
@[reassoc (attr := simp)]
theorem gradedCochainComplexInclusion_comp {𝒦 : ℤ → Submodule R M}
    {hdegP : LinearMap.IsHomogeneous dM 𝒦 𝒦 1} {hsqP : ∀ p (x : 𝒦 p), dM (dM x) = 0}
    (h : ∀ n, ℳ n ≤ 𝒩 n) (h' : ∀ n, 𝒩 n ≤ 𝒦 n) :
    gradedCochainComplexInclusion (hdeg := hdeg) (hsq := hsq) (hdegN := hdegN) (hsqN := hsqN) h ≫
        gradedCochainComplexInclusion (hdegN := hdegP) (hsqN := hsqP) h' =
      gradedCochainComplexInclusion fun n ↦ (h n).trans (h' n) :=
  gradedCochainComplex_hom_ext fun _ _ ↦ by
    simp only [gradedCochainComplexInclusion_apply, HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply]

/-- A cochain inclusion of grading submodules is injective in each degree. -/
theorem injective_gradedCochainComplexInclusion_f (h : ∀ n, ℳ n ≤ 𝒩 n) (n : ℤ) :
    Function.Injective ((gradedCochainComplexInclusion (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdegN) (hsqN := hsqN) h).f n) := fun x y hxy ↦
  (gradedCochainComplexXEquiv n).injective <| Subtype.ext <| by
    simpa only [gradedCochainComplexInclusion_apply] using
      congrArg (fun z ↦ (gradedCochainComplexXEquiv (hdeg := hdegN) (hsq := hsqN) n z : M)) hxy

instance mono_gradedCochainComplexInclusion (h : ∀ n, ℳ n ≤ 𝒩 n) :
    Mono (gradedCochainComplexInclusion (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdegN) (hsqN := hsqN) h) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    (ModuleCat.mono_iff_injective _).mpr (injective_gradedCochainComplexInclusion_f h n)

/-- The image of a cochain inclusion of grading submodules consists, in degree `n`, of the
elements lying in the smaller submodule `ℳ n`. -/
theorem mem_range_gradedCochainComplexInclusion_f_iff (h : ∀ n, ℳ n ≤ 𝒩 n) (n : ℤ)
    (x : (gradedCochainComplex 𝒩 dM hdegN hsqN).X n) :
    x ∈ LinearMap.range ((gradedCochainComplexInclusion (hdeg := hdeg) (hsq := hsq) h).f n).hom ↔
      (gradedCochainComplexXEquiv n x : M) ∈ ℳ n := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [gradedCochainComplexInclusion_apply]
    exact (gradedCochainComplexXEquiv n y).property
  · intro hx
    refine ⟨(gradedCochainComplexXEquiv n).symm ⟨_, hx⟩,
      (gradedCochainComplexXEquiv n).injective (Subtype.ext ?_)⟩
    simp only [gradedCochainComplexInclusion_apply, LinearEquiv.apply_symm_apply]

end Inclusion

/-- The graded cochain complex in a common module universe. Its degree-`p` term is
`ULift (ℳ p)`, and its differential is the lifted restriction of `dM`. -/
noncomputable def gradedCochainComplexLift.{uLift} (ℳ : ℤ → Submodule R M) (dM : M →ₗ[R] M)
    (hdeg : LinearMap.IsHomogeneous dM ℳ ℳ 1) (hsq : ∀ p (x : ℳ p), dM (dM x) = 0) :
    CochainComplex (ModuleCat.{max uM uLift} R) ℤ :=
  (ModuleCat.uliftFunctor.{uLift, uM} R).mapHomologicalComplex (ComplexShape.up ℤ) |>.obj
    (gradedCochainComplex ℳ dM hdeg hsq)

/-- The degree-`p` term of the lifted complex is the lifted homogeneous submodule. -/
@[simp]
theorem gradedCochainComplexLift_X (p : ℤ) :
    (gradedCochainComplexLift.{uR, uM, uExtra} ℳ dM hdeg hsq).X p =
      ModuleCat.of R (ULift.{uExtra} (ℳ p)) := by
  simp [gradedCochainComplexLift]

/-- The degree-`p` differential of the lifted complex is the lifted restriction of `dM`,
transported along the identifications of its source and target terms. -/
@[simp]
theorem gradedCochainComplexLift_d (p : ℤ) :
    (gradedCochainComplexLift.{uR, uM, uExtra} ℳ dM hdeg hsq).d p (p + 1) =
      eqToHom (gradedCochainComplexLift_X.{uR, uM, uExtra}
        (hdeg := hdeg) (hsq := hsq) p) ≫
        ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
          ((dM.restrict (p := ℳ p) (q := ℳ (p + 1))
            fun _ hx ↦ hdeg.map_mem hx).comp ULift.moduleEquiv.toLinearMap)) ≫
        eqToHom (gradedCochainComplexLift_X.{uR, uM, uExtra}
          (hdeg := hdeg) (hsq := hsq) (p + 1)).symm := by
  have hp : gradedCochainComplexLift_X.{uR, uM, uExtra}
      (hdeg := hdeg) (hsq := hsq) p = rfl := Subsingleton.elim _ _
  have hp1 : gradedCochainComplexLift_X.{uR, uM, uExtra}
      (hdeg := hdeg) (hsq := hsq) (p + 1) = rfl := Subsingleton.elim _ _
  rw [hp, hp1]
  unfold gradedCochainComplexLift gradedCochainComplex
  dsimp only [Functor.mapHomologicalComplex]
  simp only [CochainComplex.of_d]
  rfl

private theorem gradedCochainComplexLift_X_proof_eq_rfl (p : ℤ) :
    gradedCochainComplexLift_X.{uR, uM, uExtra} (hdeg := hdeg) (hsq := hsq) p = rfl :=
  Subsingleton.elim _ _

/-- The differential of the lifted complex acts by the original differential on homogeneous
elements. -/
theorem gradedCochainComplexLift_d_apply (p : ℤ) (x : ℳ p) :
    (eqToHom (gradedCochainComplexLift_X.{uR, uM, uExtra} (hdeg := hdeg)
      (hsq := hsq) (p + 1))
        ((gradedCochainComplexLift.{uR, uM, uExtra} ℳ dM hdeg hsq).d p (p + 1)
          (eqToHom (gradedCochainComplexLift_X.{uR, uM, uExtra} (hdeg := hdeg)
            (hsq := hsq) p).symm (ULift.up x)))).down.val = dM x := by
  rw [gradedCochainComplexLift_d]
  rw [gradedCochainComplexLift_X_proof_eq_rfl,
    gradedCochainComplexLift_X_proof_eq_rfl]
  rfl

section LiftHom

variable {N : Type uM} [AddCommGroup N] [Module R N]
  {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
  {hdegN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1}
  {hsqN : ∀ p (x : 𝒩 p), dN (dN x) = 0}

/-- The cochain map `gradedCochainComplexLift ℳ dM ⟶ gradedCochainComplexLift 𝒩 dN` induced by
a degree-preserving linear map `f` commuting with the differentials. For carriers in the same
universe, this is the image of `gradedCochainComplexHom f` under the `ULift` functor. -/
noncomputable def gradedCochainComplexLiftHom (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x)) :
    gradedCochainComplexLift.{uR, uM, uExtra} ℳ dM hdeg hsq ⟶
      gradedCochainComplexLift.{uR, uM, uExtra} 𝒩 dN hdegN hsqN :=
  ((ModuleCat.uliftFunctor.{uExtra, uM} R).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (gradedCochainComplexHom (hdeg := hdeg) (hsq := hsq) (hdegN := hdegN) (hsqN := hsqN)
      f hf hcomm)

/-- Lifting the map induced by the identity gives the identity. -/
@[simp]
theorem gradedCochainComplexLiftHom_id :
    gradedCochainComplexLiftHom.{uR, uM, uExtra} (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdeg) (hsqN := hsq)
      (LinearMap.id : M →ₗ[R] M) (LinearMap.isHomogeneous_id ℳ) (fun _ _ ↦ rfl) = 𝟙 _ := by
  unfold gradedCochainComplexLiftHom
  rw [gradedCochainComplexHom_id]
  exact CategoryTheory.Functor.map_id _ _

/-- Lifted cochain maps preserve composition. -/
theorem gradedCochainComplexLiftHom_comp {P : Type uM} [AddCommGroup P] [Module R P]
    {𝒦 : ℤ → Submodule R P} {dP : P →ₗ[R] P} {hdegP : LinearMap.IsHomogeneous dP 𝒦 𝒦 1}
    {hsqP : ∀ p (x : 𝒦 p), dP (dP x) = 0} (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hg : LinearMap.IsHomogeneous g 𝒩 𝒦 0)
    (hcommf : ∀ p (x : ℳ p), dN (f x) = f (dM x)) (hcommg : ∀ p (x : 𝒩 p), dP (g x) = g (dN x)) :
    gradedCochainComplexLiftHom.{uR, uM, uExtra} (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdegP) (hsqN := hsqP)
      (g ∘ₗ f) (by simpa only [add_zero] using hg.comp hf)
      (fun p x ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply,
          hcommg p ⟨f x, by simpa only [add_zero] using hf.map_mem x.property⟩, hcommf p x]) =
      gradedCochainComplexLiftHom (hdegN := hdegN) (hsqN := hsqN) f hf hcommf ≫
        gradedCochainComplexLiftHom g hg hcommg := by
  unfold gradedCochainComplexLiftHom
  rw [gradedCochainComplexHom_comp (hdegN := hdegN) (hsqN := hsqN) f g hf hg hcommf hcommg]
  exact CategoryTheory.Functor.map_comp _ _ _

/-- On underlying elements the lifted cochain map acts by the original linear map. -/
@[simp]
theorem gradedCochainComplexLiftHom_f_apply (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x))
    (n : ℤ) (x : (gradedCochainComplexLift.{uR, uM, uExtra} ℳ dM hdeg hsq).X n) :
    (eqToHom (gradedCochainComplexLift_X.{uR, uM, uExtra} (hdeg := hdegN) (hsq := hsqN) n)
      ((gradedCochainComplexLiftHom.{uR, uM, uExtra} (hdeg := hdeg) (hsq := hsq)
        (hdegN := hdegN) (hsqN := hsqN) f hf hcomm).f n x)).down.val =
    f (eqToHom (gradedCochainComplexLift_X (hdeg := hdeg) (hsq := hsq) n) x).down.val := by
  rw [gradedCochainComplexLift_X_proof_eq_rfl, gradedCochainComplexLift_X_proof_eq_rfl]
  -- The lifted restriction sends the underlying element to its image under f.
  rfl

end LiftHom

universe uN uP

variable {N : Type uN} [AddCommGroup N] [Module R N]
  {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
  {hdegN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1}
  {hsqN : ∀ p (x : 𝒩 p), dN (dN x) = 0}

/-- A degree-preserving linear map commuting with differentials induces a map between the
cochain complexes assembled from graded modules, even when their carriers have different
universes. -/
noncomputable def gradedCochainComplexMap (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x)) :
    gradedCochainComplexLift.{uR, uM, max uN uExtra} ℳ dM hdeg hsq ⟶
      gradedCochainComplexLift.{uR, uN, max uM uExtra} 𝒩 dN hdegN hsqN :=
  CochainComplex.ofHom (fun n ↦ by
    -- The lifted terms reduce to `ModuleCat.of` on `ULift` by the object formula of
    -- `ModuleCat.uliftFunctor`; this lets `ofHom` use the explicit lifted linear map.
    change ModuleCat.of R (ULift.{max uN uExtra} (ℳ n)) ⟶
      ModuleCat.of R (ULift.{max uM uExtra} (𝒩 n))
    exact ModuleCat.ofHom <|
      ULift.moduleEquiv.symm.toLinearMap.comp <|
        ((f.restrict (fun _ hx ↦ by simpa only [add_zero] using hf.map_mem hx)).comp
          ULift.moduleEquiv.toLinearMap)) (fun i ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    apply Subtype.ext
    dsimp [gradedCochainComplexLift, gradedCochainComplex, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    -- The argument is an element of the lifted homogeneous submodule.
    change ULift.{max uN uExtra} (ℳ i) at x
    simp only [CochainComplex.of_d]
    -- Unwrap the two `ULift` values and the restricted maps to apply `hcomm`.
    change f (dM x.down.val) = dN (f x.down.val)
    exact (hcomm i x.down).symm)

/-- On a homogeneous element, the induced cochain map is the original linear map. -/
@[simp]
theorem gradedCochainComplexMap_f_apply (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x)) (n : ℤ) (x : ℳ n) :
    (eqToHom (gradedCochainComplexLift_X.{uR, uN, max uM uExtra} (hdeg := hdegN) (hsq := hsqN) n)
      ((gradedCochainComplexMap (hdeg := hdeg) (hsq := hsq) (hdegN := hdegN)
        (hsqN := hsqN) f hf hcomm).f n
          (eqToHom (gradedCochainComplexLift_X.{uR, uM, max uN uExtra} n).symm
            (ULift.up x)))).down.val = f x := by
  rw [gradedCochainComplexLift_X_proof_eq_rfl,
    gradedCochainComplexLift_X_proof_eq_rfl]
  unfold gradedCochainComplexMap
  dsimp only [CochainComplex.ofHom, ModuleCat.ofHom_apply, LinearMap.comp_apply]
  -- The two `ULift.moduleEquiv` maps and the restricted linear map evaluate on `x`.
  change f x = f x
  rfl

/-- The induced cochain map depends only on the underlying linear map. -/
theorem gradedCochainComplexMap_congr {f g : M →ₗ[R] N} (h : f = g)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hg : LinearMap.IsHomogeneous g ℳ 𝒩 0)
    (hcommf : ∀ p (x : ℳ p), dN (f x) = f (dM x))
    (hcommg : ∀ p (x : ℳ p), dN (g x) = g (dM x)) :
    gradedCochainComplexMap (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdegN) (hsqN := hsqN) f hf hcommf =
    gradedCochainComplexMap (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdegN) (hsqN := hsqN) g hg hcommg := by
  subst g
  rfl

/-- The cochain map induced by the identity linear map is the identity. -/
@[simp]
theorem gradedCochainComplexMap_id :
    gradedCochainComplexMap (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdeg) (hsqN := hsq) (LinearMap.id : M →ₗ[R] M)
      (LinearMap.isHomogeneous_id ℳ) (fun _ _ ↦ rfl) =
        𝟙 (gradedCochainComplexLift.{uR, uM, max uM uExtra} ℳ dM hdeg hsq) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  cases x with
  | up x =>
    apply ULift.ext
    apply Subtype.ext
    exact gradedCochainComplexMap_f_apply.{uR, uM, max uM uExtra, uM}
      (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdeg) (hsqN := hsq) (LinearMap.id : M →ₗ[R] M)
      (LinearMap.isHomogeneous_id ℳ) (fun _ _ ↦ rfl) n x

variable {P : Type uP} [AddCommGroup P] [Module R P]
  {𝒦 : ℤ → Submodule R P} {dP : P →ₗ[R] P}
  {hdegP : LinearMap.IsHomogeneous dP 𝒦 𝒦 1}
  {hsqP : ∀ p (x : 𝒦 p), dP (dP x) = 0}

/-- Cochain maps assembled from graded linear maps preserve composition. -/
theorem gradedCochainComplexMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hg : LinearMap.IsHomogeneous g 𝒩 𝒦 0)
    (hcommf : ∀ p (x : ℳ p), dN (f x) = f (dM x))
    (hcommg : ∀ p (x : 𝒩 p), dP (g x) = g (dN x)) :
    gradedCochainComplexMap.{uR, uM, max uN uExtra, uP} (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdegP) (hsqN := hsqP) (g.comp f)
        (by simpa using hg.comp hf)
        (fun p x ↦ by
          have hfx : f x ∈ 𝒩 p := by
            simpa only [add_zero] using hf.map_mem x.property
          rw [LinearMap.comp_apply, hcommg p ⟨f x, hfx⟩,
            hcommf p x, LinearMap.comp_apply]) =
        gradedCochainComplexMap.{uR, uM, max uP uExtra, uN} (hdeg := hdeg) (hsq := hsq)
          (hdegN := hdegN) (hsqN := hsqN) f hf hcommf ≫
        gradedCochainComplexMap.{uR, uN, max uM uExtra, uP} (hdeg := hdegN) (hsq := hsqN)
          (hdegN := hdegP) (hsqN := hsqP) g hg hcommg := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  cases x with
  | up x =>
    apply ULift.ext
    apply Subtype.ext
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp]
    -- `gradedCochainComplexMap` uses `CochainComplex.ofHom` on lifted restricted maps.
    -- After extensionality, `ModuleCat.ofHom` and `ULift` evaluate definitionally;
    -- this is the component formula recorded by `gradedCochainComplexMap_f_apply`.
    change g (f x.val) = g (f x.val)
    rfl


section ULiftIndependence

universe uW

/-- Lifting the universe of the lifted graded cochain complex once more is the lifted complex in
the larger universe. -/
private noncomputable def gradedCochainComplexLiftULiftIso :
    ((ModuleCat.uliftFunctor.{uW, max uM uExtra} R).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (gradedCochainComplexLift.{uR, uM, uExtra} ℳ dM hdeg hsq) ≅
      gradedCochainComplexLift.{uR, uM, max uExtra uW} ℳ dM hdeg hsq :=
  (Functor.mapHomologicalComplexCompIso
    (ModuleCat.uliftFunctorCompIso (R := R)) (ComplexShape.up ℤ)).app
      (gradedCochainComplex ℳ dM hdeg hsq)

/-- The components of the inverse of `gradedCochainComplexLiftULiftIso` are those of the inverse
of `ModuleCat.uliftFunctorCompIso`. -/
private theorem gradedCochainComplexLiftULiftIso_inv_f (n : ℤ) :
    (gradedCochainComplexLiftULiftIso.{uR, uM, uExtra, uW} (hdeg := hdeg) (hsq := hsq)).inv.f n =
      (ModuleCat.uliftFunctorCompIso (R := R)).inv.app ((gradedCochainComplex ℳ dM hdeg hsq).X n) :=
  (rfl)

variable {N : Type uN} [AddCommGroup N] [Module R N]
  {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
  {hdegN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1}
  {hsqN : ∀ p (x : 𝒩 p), dN (dN x) = 0}

/-- Whether the induced map of lifted graded cochain complexes is a quasi-isomorphism does not
depend on the universe it is lifted to. -/
theorem quasiIso_gradedCochainComplexMap_iff (f : M →ₗ[R] N)
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hcomm : ∀ p (x : ℳ p), dN (f x) = f (dM x)) :
    QuasiIso (gradedCochainComplexMap.{uR, uM, max uExtra uW, uN} (hdeg := hdeg) (hsq := hsq)
      (hdegN := hdegN) (hsqN := hsqN) f hf hcomm) ↔
      QuasiIso (gradedCochainComplexMap.{uR, uM, uExtra, uN} (hdeg := hdeg) (hsq := hsq)
        (hdegN := hdegN) (hsqN := hsqN) f hf hcomm) := by
  -- The lifting isomorphisms commute with the two induced maps; on elements both composites lower
  -- through the lifts, apply `f` and lift again (`ModuleCat.uliftFunctorCompIso_inv_app_apply`).
  have hw : (gradedCochainComplexLiftULiftIso.{uR, uM, max uN uExtra, uW}
        (hdeg := hdeg) (hsq := hsq)).inv ≫
      ((ModuleCat.uliftFunctor.{uW, max uM uN uExtra} R).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (gradedCochainComplexMap.{uR, uM, uExtra, uN} (hdeg := hdeg)
          (hsq := hsq) (hdegN := hdegN) (hsqN := hsqN) f hf hcomm) =
      gradedCochainComplexMap.{uR, uM, max uExtra uW, uN} (hdeg := hdeg) (hsq := hsq)
          (hdegN := hdegN) (hsqN := hsqN) f hf hcomm ≫
        (gradedCochainComplexLiftULiftIso.{uR, uN, max uM uExtra, uW}
          (hdeg := hdegN) (hsq := hsqN)).inv := by
    apply HomologicalComplex.hom_ext
    intro n
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      gradedCochainComplexLiftULiftIso_inv_f, gradedCochainComplexLiftULiftIso_inv_f,
      Functor.mapHomologicalComplex_map_f]
    ext x
    refine (congrArg (ModuleCat.Hom.hom ((ModuleCat.uliftFunctor.{uW, max uM uN uExtra} R).map
        ((gradedCochainComplexMap.{uR, uM, uExtra, uN} (hdeg := hdeg) (hsq := hsq)
          (hdegN := hdegN) (hsqN := hsqN) f hf hcomm).f n)))
        (ModuleCat.uliftFunctorCompIso_inv_app_apply.{uM, uR, max uN uExtra, uW} _ x)).trans
      (Eq.trans ?_
        (ModuleCat.uliftFunctorCompIso_inv_app_apply.{uN, uR, max uM uExtra, uW} _ _).symm)
    -- Both sides are `x` lowered through the lifts, mapped by `f`, and lifted once.
    rfl
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.uliftFunctor.{uW, max uM uN uExtra} R)]
  exact quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (gradedCochainComplexLiftULiftIso.{uR, uM, max uN uExtra, uW}).symm
    (gradedCochainComplexLiftULiftIso.{uR, uN, max uM uExtra, uW}).symm hw)

end ULiftIndependence

end TauCeti
