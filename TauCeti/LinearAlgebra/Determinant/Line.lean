/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Ray
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import TauCeti.LinearAlgebra.LinearMap.Ker
public import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Determinant lines of modules and of linear maps

The *determinant line* of a module `V` of rank `n` is its top exterior power `⋀ⁿ V`
(`TauCeti.detLine`). For a finite free module it is free of rank one. A linear isomorphism
`e : V ≃ W` induces an isomorphism of determinant lines sending `v₁ ∧ ⋯ ∧ vₙ` to
`e v₁ ∧ ⋯ ∧ e vₙ` (`LinearEquiv.detLineCongr`), functorially. More generally, any linear map
`f : V → W` between modules of the same rank induces `det f : det V → det W` by the
exterior-power functor (`LinearMap.detLineMap`), with no scalar chosen; between
finite-dimensional spaces over a field it is bijective exactly when `f` is, and zero otherwise
(`LinearMap.detLineMap_eq_zero_of_not_bijective`). A module of rank zero
has determinant line canonically `R`, the empty wedge product going to `1`
(`TauCeti.detLineEquivOfFinrankEqZero`), and a module of rank one is its own determinant line
(`TauCeti.detLineEquivOfFinrankEqOne`).

The determinant line of a linear map `f : M → N` is
`det (ker f) ⊗ (det (coker f))^*` (`LinearMap.detLine`), with the cokernel `N ⧸ range f`. When
kernel and cokernel are finite-dimensional, for example for a Fredholm operator, it is a line
(`LinearMap.finrank_detLine`). Orientations of moduli spaces in Morse and Floer theory are
orientations of these lines for the linearized operators: as the operator varies, kernel and
cokernel jump, but the determinant lines fit together into a line bundle, a construction not
carried out here. This file sets up the pointwise object:

* an isomorphism `f.detLine ≃ R` when `f` is bijective (`LinearMap.detLineEquivOfBijective`), and
  `f.detLine ≃ det (ker f)` when `f` is surjective (`LinearMap.detLineEquivOfSurjective`);
* the isomorphism `f.detLine ≃ g.detLine` induced by isomorphisms of kernels and of cokernels
  (`LinearMap.detLineCongrKerCoker`);
* the transport of determinant lines along a commuting square whose horizontal sides are linear
  isomorphisms (`LinearMap.detLineCongr`), which is how a change of trivialization acts.

An automorphism of a free module acts on its determinant line by its determinant
(`LinearEquiv.detLineCongr_apply_eq_det_smul`). Consequently, automorphisms `e₁` of the source and
`e₂` of the target of `f` commuting with `f` act on the determinant line of `f` by
`det k₁ * (det k₂)⁻¹`, where `k₁` and `k₂` are the automorphisms they induce on the kernel and on
the cokernel (`LinearMap.detLineCongr_apply_eq_det_smul`). If a unit `c` acts by multiplication
on both the source and the target of `f`, the induced transport of the determinant line of `f` is
multiplication by `c ^ ind f`, with `ind f = dim (ker f) - dim (coker f)`
(`LinearMap.detLineCongr_apply_of_forall_eq_smul`). For `c = -1` this is the sign
`(-1) ^ (dim (ker f) + dim (coker f))` (`LinearMap.detLineCongr_neg_apply`); for instance, complex
conjugation of a connection acts on its imaginary-valued deformations, and on the determinant line
of the real deformation operator, by this sign. This application to charge conjugation in
Seiberg–Witten theory follows [Taubes, *SW ⇒ Gr*] and [Morgan, *The Seiberg–Witten equations*];
the linear algebra itself is standard.

An isomorphism between modules with bases `b` and `b'` sends the exterior product of `b` to the
determinant of its matrix in these bases times the exterior product of `b'`
(`LinearEquiv.detLineCongr_eq_det_toMatrix_smul`).

## Main definitions

* `TauCeti.detLine R V`: the top exterior power `⋀[R]^(finrank R V) V`.
* `LinearMap.detLineMap f h`: the map `det V → det W` induced by `f : V →ₗ[R] W` when
  `h : dim V = dim W`.
* `LinearEquiv.detLineCongr`: the isomorphism of determinant lines induced by `V ≃ₗ[R] W`.
* `TauCeti.detLineEquivOfFinrankEqZero`: the determinant line of a rank-zero module is `R`.
* `TauCeti.detLineEquivOfFinrankEqOne`: a module of rank one is its own determinant line.
* `LinearMap.detLine f`: the determinant line `det (ker f) ⊗ (det (N ⧸ range f))^*` of `f`.
* `LinearMap.detLineEquivOfBijective`: the determinant line of a bijective map is `R`.
* `LinearMap.detLineEquivOfBijective_symm_one_eq_ιMulti_tmul`: the element `1` of the
  determinant line of a bijective map is the empty exterior product of the kernel tensored with
  the trivialization of the determinant line of the cokernel.
* `LinearMap.detLineEquivOfSurjective`: the determinant line of a surjective map is that of its
  kernel.
* `LinearMap.detLineCongrKerCoker`: the isomorphism of determinant lines induced by isomorphisms
  of kernels and of cokernels.
* `LinearMap.detLineCongr`: transport of determinant lines along a commuting square.
* `LinearMap.detLineCongrOfEq`: the identification of the determinant lines of equal maps.
* `LinearMap.instNegRayDetLine`, `LinearMap.instInvolutiveNegRayDetLine`: the opposite orientation
  of the determinant line of `f`, as `Module.Ray`'s negation, found by instance search.

## Main results

* `TauCeti.finrank_detLine`: the determinant line of a free module has rank one (for a module that
  is not finite, by the `finrank = 0` convention).
* `TauCeti.instInvertibleDetLine`: the determinant line of a finite free module is an invertible
  module.
* `TauCeti.ι_mul_coe_detLine_eq_zero`: a vector times an element of `det M` vanishes in the
  exterior algebra of a finite free module `M`, and so do their images under any linear map
  (`TauCeti.map_ι_mul_map_coe_detLine_eq_zero`).
* `TauCeti.exists_detLine_coe_eq_ιMulti`: an exterior product of `dim V` vectors, counted through
  any `n = dim V`, is an element of `det V`; over a field, for independent vectors it is a nonzero
  element at which some functional is `1` (`TauCeti.exists_detLine_coe_eq_ιMulti_and_apply_eq_one`).
* `TauCeti.exteriorPower.alternatingMapLinearEquiv_bijective`: over a field, a nonzero alternating
  `n`-form on an `n`-dimensional space with values in a line induces an isomorphism of the top
  exterior power onto the line.
* `LinearMap.detLineMap_id`, `LinearMap.detLineMap_comp`: functoriality of the induced maps;
  `LinearEquiv.detLineMap_toLinearMap`: for an isomorphism it is `LinearEquiv.detLineCongr`.
* `LinearMap.detLineMap_eq_det_toMatrix_smul`: the determinant of the matrix of `f` is the scalar
  by which `det f` relates exterior products of bases.
* `LinearMap.detLineMap_apply_eq_det_smul`: an endomorphism acts on the determinant line by its
  determinant.
* `LinearMap.detLineMap_bijective_iff`: for finite-dimensional spaces over a field, `det f` is
  bijective iff `f` is.
* `LinearEquiv.detLineCongr_refl`, `LinearEquiv.detLineCongr_trans`,
  `LinearEquiv.detLineCongr_symm`: the induced isomorphisms are functorial.
* `LinearEquiv.detLineCongr_apply_eq_det_smul`: an automorphism acts on the determinant line by
  its determinant.
* `LinearEquiv.rTensor_detLineCongr_apply_eq_det_smul`: two isomorphisms `V ≃ W` induce
  isomorphisms of determinant lines, tensored with any module, differing by the determinant of the
  change.
* `LinearEquiv.detLineCongr_neg_apply`: negation acts on the determinant line by
  `(-1) ^ finrank R V`.
* `LinearEquiv.detLineCongr_symm_dualMap_apply_eq_det_symm_smul`,
  `LinearEquiv.lTensor_detLineCongr_symm_dualMap_apply`: an automorphism `e` acts on the dual of
  the determinant line, and on the dual factor of `X ⊗ (det W)^*`, by `det e⁻¹`.
* `LinearEquiv.tensorProductCongr_detLineCongr_apply_eq_det_smul`: automorphisms `e` of `V` and
  `e'` of `W` act on `det V ⊗ (det W)^*` by `det e * (det e')⁻¹`.
* `LinearEquiv.tensorProductCongr_detLineCongr_symm`,
  `LinearEquiv.tensorProductCongr_detLineCongr_trans`: the transport of `det V ⊗ (det W)^*` along
  isomorphisms of `V` and of `W` is functorial.
* `LinearMap.finrank_detLine`: the determinant line of a linear map between vector spaces has
  dimension one (for an infinite-dimensional kernel or cokernel, by the `finrank = 0`
  convention).
* `LinearMap.detLineCongr_refl`, `LinearMap.detLineCongr_trans` and `LinearMap.detLineCongr_symm`:
  transport along commuting squares is functorial.
* `LinearMap.detLineCongrOfEq_eq_detLineCongr`: the identification of the determinant lines of
  equal maps is transport along the commuting square of identities.
* `LinearMap.detLineCongrOfEq_rfl`, `LinearMap.detLineCongrOfEq_trans` and
  `LinearMap.detLineCongrOfEq_symm`: the identifications of the determinant lines of equal maps are
  functorial.
* `LinearMap.detLineCongrOfEq_apply_detLineCongrOfEq`: identifying there and back is the identity.
* `LinearMap.detLineEquivOfBijective_detLineCongrOfEq`: for equal bijective maps, that
  identification commutes with the identifications of the determinant lines with the scalars.
* `LinearMap.detLineCongrOfEq_detLineCongr`, and `LinearMap.map_detLineCongrOfEq_map_detLineCongr`
  for orientations: transport along commuting squares commutes with the identifications of the
  determinant lines of equal maps.
* `LinearMap.detLineCongr_congr`: transport along a commuting square depends only on its
  isomorphisms.
* `LinearMap.detLineCongr_apply_eq_det_smul`: automorphisms of source and target act on the
  determinant line by the determinant on the kernel times the inverse determinant on the cokernel.
* `LinearMap.detLineCongr_apply_of_forall_eq_smul`: multiplication by a unit `c` on source and
  target acts on the determinant line by `c ^ ind f`.
* `LinearMap.detLineCongr_neg_apply`: negation of source and target acts on the determinant line
  by `(-1) ^ (dim (ker f) + dim (coker f))`.
* `LinearMap.detLineCongrKerCoker_refl`, `LinearMap.detLineCongrKerCoker_trans` and
  `LinearMap.detLineCongrKerCoker_symm`: the isomorphisms induced on kernels and cokernels are
  functorial.
* `LinearMap.detLineEquivOfBijective_detLineCongrKerCoker`: for bijective maps, the isomorphism
  induced by isomorphisms of kernels and cokernels respects the trivializations.
* `LinearMap.detLineEquivOfSurjective_detLineCongr` and
  `LinearMap.detLineCongr_detLineEquivOfSurjective_symm`: for surjective maps, transport along a
  commuting square is transport of the kernel lines.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996) (charge conjugation).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (charge conjugation).
* D. Quillen, *Determinants of Cauchy–Riemann operators over a Riemann surface*,
  Funct. Anal. Appl. **19** (1985), 31–34.
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

variable (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V]

/-- The **determinant line** of a module `V` of rank `n`: its top exterior power `⋀ⁿ V`. For a
finite free module it is free of rank one (`TauCeti.finrank_detLine`). -/
abbrev detLine : Type _ := ⋀[R]^(finrank R V) V

/-- The determinant line of a free module has rank one. For a module that is not finite, `finrank`
is `0` by convention and the determinant line is `⋀⁰ V ≃ R`. -/
theorem finrank_detLine [Nontrivial R] [Module.Free R V] :
    finrank R (detLine R V) = 1 := by
  by_cases hV : Module.Finite R V
  · simp [detLine]
  · have h : finrank R V = 0 := Module.finrank_of_not_finite hV
    unfold detLine
    rw [h]
    exact (exteriorPower.zeroEquiv R V).finrank_eq.trans (Module.finrank_self R)

/-- The determinant line of a finite free module is an invertible module, so that it cancels
against its dual: `det V ⊗ (det V)^* ≃ R` (`Module.Invertible.linearEquiv`). -/
instance instInvertibleDetLine [Module.Free R V] [Module.Finite R V] :
    Module.Invertible R (detLine R V) :=
  exteriorPower.invertible_of_rankAtStalk_eq fun p ↦ by simp

/-- A vector times an element of the top exterior power `det M` of a finite free module vanishes in
the exterior algebra of `M`, since it lies in the exterior power of degree `dim M + 1`. -/
theorem ι_mul_coe_detLine_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (m : M) (a : detLine R M) :
    ExteriorAlgebra.ι R m * (a : ExteriorAlgebra R M) = 0 := by
  have hmem : ExteriorAlgebra.ι R m * (a : ExteriorAlgebra R M) ∈ ⋀[R]^(1 + finrank R M) M :=
    SetLike.GradedMul.mul_mem (ExteriorAlgebra.ι_mem_exteriorPower_one m) a.property
  exact congrArg Subtype.val
    (exteriorPower.eq_zero_of_finrank_lt _ (by omega) ⟨_, hmem⟩ : (⟨_, hmem⟩ : ⋀[R]^_ M) = 0)

/-- The images under a linear map `φ : M → N` of a vector and of an element of the top exterior
power `det M` of a finite free module multiply to zero in the exterior algebra of `N`. -/
theorem map_ι_mul_map_coe_detLine_eq_zero {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (m : M) (a : detLine R M) :
    ExteriorAlgebra.map φ (ExteriorAlgebra.ι R m) *
      ExteriorAlgebra.map φ (a : ExteriorAlgebra R M) = 0 := by
  rw [← map_mul, ι_mul_coe_detLine_eq_zero, map_zero]

namespace exteriorPower

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- **The top exterior power of a space.** Over a field, a nonzero alternating `n`-form `η` on an
`n`-dimensional space `V` with values in a line `W` induces a bijection from `⋀ⁿ V` onto `W`. -/
theorem alternatingMapLinearEquiv_bijective {n : ℕ} (hV : finrank K V = n)
    (hW : finrank K W = 1) {η : V [⋀^Fin n]→ₗ[K] W} (hη : η ≠ 0) :
    Function.Bijective (_root_.exteriorPower.alternatingMapLinearEquiv η) := by
  have hdom : finrank K (⋀[K]^n V) = 1 := by
    subst hV
    exact finrank_detLine K V
  have : FiniteDimensional K (⋀[K]^n V) := Module.finite_of_finrank_eq_succ hdom
  have : FiniteDimensional K W := Module.finite_of_finrank_eq_succ hW
  have hsurj : Function.Surjective (_root_.exteriorPower.alternatingMapLinearEquiv η) :=
    surjective_of_ne_zero_of_finrank_eq_one hW
      (_root_.exteriorPower.alternatingMapLinearEquiv.map_ne_zero_iff.2 hη)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdom.trans hW.symm)).2 hsurj, hsurj⟩

end exteriorPower

end TauCeti

namespace LinearMap

open TauCeti

variable {R : Type*} [CommRing R] {V W U : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- The map of determinant lines `det V → det W` induced by a linear map `f : V → W` between
modules of the same rank: the exterior-power functor applied to `f`, sending `v₁ ∧ ⋯ ∧ vₙ` to
`f v₁ ∧ ⋯ ∧ f vₙ` (`LinearMap.detLineMap_ιMulti`). For an isomorphism it is
`LinearEquiv.detLineCongr` (`LinearEquiv.detLineMap_toLinearMap`). -/
def detLineMap (f : V →ₗ[R] W) (h : finrank R V = finrank R W) :
    detLine R V →ₗ[R] detLine R W :=
  (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· W) h)).toLinearMap ∘ₗ exteriorPower.map _ f

/-- Under the inclusion of determinant lines into exterior algebras, `LinearMap.detLineMap` is the
algebra map induced by `f`. -/
@[simp]
theorem coe_detLineMap (f : V →ₗ[R] W) (h : finrank R V = finrank R W) (x : detLine R V) :
    (f.detLineMap h x : ExteriorAlgebra R W) = ExteriorAlgebra.map f x := by
  rw [detLineMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofEq_apply]
  exact exteriorPower.coe_map _ x

/-- `LinearMap.detLineMap` sends `v₁ ∧ ⋯ ∧ vₙ` to `f v₁ ∧ ⋯ ∧ f vₙ`, with the family reindexed
along `dim V = dim W` by `Fin.cast h.symm`. -/
@[simp]
theorem detLineMap_ιMulti (f : V →ₗ[R] W) (h : finrank R V = finrank R W)
    (v : Fin (finrank R V) → V) :
    f.detLineMap h (exteriorPower.ιMulti R _ v) =
      exteriorPower.ιMulti R _ (f ∘ v ∘ Fin.cast h.symm) := by
  rw [detLineMap, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    LinearEquiv.coe_toLinearMap, exteriorPower.ofEq_ιMulti h, Function.comp_assoc]

/-- `LinearMap.detLineMap` sends an element of the determinant line given in the exterior algebra
as the exterior product of a family `v` to the exterior product of the image of `v`. Unlike
`LinearMap.detLineMap_ιMulti`, `v` may be indexed by any `Fin n` with `n = dim V`, and no
`Fin.cast` renumbering appears. -/
theorem coe_detLineMap_of_coe_eq_ιMulti (f : V →ₗ[R] W) (h : finrank R V = finrank R W)
    {x : detLine R V} {n : ℕ} {v : Fin n → V}
    (hx : (x : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R n v) :
    (f.detLineMap h x : ExteriorAlgebra R W) = ExteriorAlgebra.ιMulti R n (f ∘ v) := by
  rw [coe_detLineMap, hx, ExteriorAlgebra.map_apply_ιMulti]

/-- **Functoriality of determinant lines, identity**: the identity of `V` induces the identity of
`det V`. -/
@[simp]
theorem detLineMap_id : (LinearMap.id : V →ₗ[R] V).detLineMap rfl = LinearMap.id := by
  ext x
  simp

/-- **Functoriality of determinant lines, composition**: `det (g ∘ f) = det g ∘ det f`, for the
rank equality `dim V = dim U` composed from those of `f` and `g`. -/
theorem detLineMap_comp (g : W →ₗ[R] U) (f : V →ₗ[R] W) (hg : finrank R W = finrank R U)
    (hf : finrank R V = finrank R W) :
    (g ∘ₗ f).detLineMap (hf.trans hg) = g.detLineMap hg ∘ₗ f.detLineMap hf := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.comp_apply, coe_detLineMap, coe_detLineMap, coe_detLineMap,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

/-- **The determinant of a map relates the exterior products of bases**: `det f` sends the
exterior product of a basis `b` of `V` to the determinant of the matrix of `f` in the bases `b`
and `b'`, times the exterior product of the basis `b'` of `W`. -/
theorem detLineMap_eq_det_toMatrix_smul {n : ℕ} (f : V →ₗ[R] W) (h : finrank R V = finrank R W)
    (b : Basis (Fin n) R V) (b' : Basis (Fin n) R W) {x : detLine R V}
    (hx : (x : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R n b) {y : detLine R W}
    (hy : (y : ExteriorAlgebra R W) = ExteriorAlgebra.ιMulti R n b') :
    f.detLineMap h x = (LinearMap.toMatrix b b' f).det • y := by
  refine Subtype.ext ?_
  have h' := congrArg Subtype.val (b'.exteriorPower_ιMulti_eq_det_smul (f ∘ b))
  simp only [Submodule.coe_smul, exteriorPower.ιMulti_apply_coe] at h'
  rw [coe_detLineMap_of_coe_eq_ιMulti f h hx, Submodule.coe_smul, hy, h', Basis.det_apply,
    LinearMap.toMatrix_eq_basisToMatrix]

/-- An endomorphism of a free module acts on its determinant line by multiplication by its
determinant. -/
theorem detLineMap_apply_eq_det_smul [Module.Free R V] (f : V →ₗ[R] V)
    (h : finrank R V = finrank R V) (x : detLine R V) :
    f.detLineMap h x = LinearMap.det f • x := by
  refine Subtype.ext ?_
  rw [coe_detLineMap, ← exteriorPower.coe_map, LinearMap.map_exteriorPower_finrank_eq_det_smul]
  simp

end LinearMap

namespace LinearEquiv

open TauCeti

variable {R : Type*} [CommRing R] {V W U : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- The isomorphism of determinant lines `det V ≃ det W` induced by a linear isomorphism
`e : V ≃ W`. It sends `v₁ ∧ ⋯ ∧ vₙ` to `e v₁ ∧ ⋯ ∧ e vₙ` (`LinearEquiv.detLineCongr_ιMulti`). As a
linear map it is `LinearMap.detLineMap` (`LinearEquiv.detLineMap_toLinearMap`). -/
def detLineCongr (e : V ≃ₗ[R] W) : detLine R V ≃ₗ[R] detLine R W :=
  (e.exteriorPower _).trans (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· W) e.finrank_eq))

/-- For an isomorphism, the induced map of determinant lines is `LinearEquiv.detLineCongr`. -/
@[simp]
theorem detLineMap_toLinearMap (e : V ≃ₗ[R] W) (h : finrank R V = finrank R W) :
    e.toLinearMap.detLineMap h = (detLineCongr e).toLinearMap := by
  rw [LinearMap.detLineMap, detLineCongr, LinearEquiv.coe_trans, exteriorPower_toLinearMap]

/-- The function underlying `LinearEquiv.detLineCongr e` is that of `LinearMap.detLineMap` applied
to `e`, so the `LinearMap.detLineMap` lemmas apply to it. -/
theorem coe_detLineCongr_eq_detLineMap (e : V ≃ₗ[R] W) :
    ⇑(detLineCongr e) = ⇑(e.toLinearMap.detLineMap e.finrank_eq) := by
  rw [detLineMap_toLinearMap, LinearEquiv.coe_toLinearMap]

@[simp]
theorem detLineCongr_ιMulti (e : V ≃ₗ[R] W) (v : Fin (finrank R V) → V) :
    detLineCongr e (exteriorPower.ιMulti R _ v) =
      exteriorPower.ιMulti R _ (e ∘ v ∘ Fin.cast e.finrank_eq.symm) := by
  rw [coe_detLineCongr_eq_detLineMap, LinearMap.detLineMap_ιMulti, LinearEquiv.coe_toLinearMap]

/-- Under the inclusion of the determinant line into the exterior algebra,
`LinearEquiv.detLineCongr` is the algebra map induced by `e`. -/
@[simp]
theorem coe_detLineCongr (e : V ≃ₗ[R] W) (x : detLine R V) :
    (detLineCongr e x : ExteriorAlgebra R W) = ExteriorAlgebra.map e.toLinearMap x := by
  rw [coe_detLineCongr_eq_detLineMap, LinearMap.coe_detLineMap]

/-- An isomorphism `e` sends an element of a determinant line that is the exterior product of a
family `v` to the exterior product of the image of `v`. Unlike `LinearEquiv.detLineCongr_ιMulti`,
the element is given by its value in the exterior algebra, so `v` may have any length and no
`Fin.cast` renumbering appears. -/
theorem coe_detLineCongr_of_coe_eq_ιMulti (e : V ≃ₗ[R] W) {x : detLine R V} {n : ℕ}
    {v : Fin n → V} (hx : (x : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R n v) :
    (detLineCongr e x : ExteriorAlgebra R W) = ExteriorAlgebra.ιMulti R n (e ∘ v) := by
  rw [coe_detLineCongr_eq_detLineMap,
    LinearMap.coe_detLineMap_of_coe_eq_ιMulti _ _ hx, LinearEquiv.coe_toLinearMap]

/-- An isomorphism `e : V ≃ W` sends the exterior product of a basis `b` of `V` to the determinant
of the matrix of `e` in the bases `b` and `b'`, times the exterior product of the basis `b'` of
`W`. -/
theorem detLineCongr_eq_det_toMatrix_smul {n : ℕ} (e : V ≃ₗ[R] W) (b : Basis (Fin n) R V)
    (b' : Basis (Fin n) R W) {x : detLine R V}
    (hx : (x : ExteriorAlgebra R V) = ExteriorAlgebra.ιMulti R n b) {y : detLine R W}
    (hy : (y : ExteriorAlgebra R W) = ExteriorAlgebra.ιMulti R n b') :
    detLineCongr e x = (LinearMap.toMatrix b b' e).det • y := by
  rw [coe_detLineCongr_eq_detLineMap]
  exact LinearMap.detLineMap_eq_det_toMatrix_smul _ _ b b' hx hy

@[simp]
theorem detLineCongr_refl : detLineCongr (LinearEquiv.refl R V) = LinearEquiv.refl R _ := by
  ext x
  simp

@[simp]
theorem detLineCongr_trans (e : V ≃ₗ[R] W) (e' : W ≃ₗ[R] U) :
    detLineCongr (e.trans e') = (detLineCongr e).trans (detLineCongr e') := by
  ext x
  simp [← LinearEquiv.comp_coe, ← ExteriorAlgebra.map_comp_map]

@[simp]
theorem detLineCongr_symm (e : V ≃ₗ[R] W) : (detLineCongr e).symm = detLineCongr e.symm := by
  refine LinearEquiv.ext fun x ↦ ?_
  rw [LinearEquiv.symm_apply_eq, ← LinearEquiv.trans_apply, ← detLineCongr_trans]
  simp

/-- An automorphism of a free module acts on its determinant line by multiplication by its
determinant. -/
theorem detLineCongr_apply_eq_det_smul [Module.Free R V] (e : V ≃ₗ[R] V) (x : detLine R V) :
    detLineCongr e x = LinearMap.det (e : V →ₗ[R] V) • x := by
  rw [coe_detLineCongr_eq_detLineMap, LinearMap.detLineMap_apply_eq_det_smul]

/-- **Changing an isomorphism of determinant lines.** Two isomorphisms `e e' : V ≃ W` out of a free
module induce isomorphisms of determinant lines, tensored on the right with any module `X`, which
differ by the determinant of the automorphism `e⁻¹ ∘ e'` of `V`. -/
theorem rTensor_detLineCongr_apply_eq_det_smul [Module.Free R V] {X : Type*} [AddCommGroup X]
    [Module R X] (e e' : V ≃ₗ[R] W) (y : detLine R V ⊗[R] X) :
    LinearEquiv.rTensor X (detLineCongr e') y =
      LinearMap.det (e'.trans e.symm : V →ₗ[R] V) • LinearEquiv.rTensor X (detLineCongr e) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a φ =>
    -- `e' = e ∘ (e⁻¹ ∘ e')`, and the automorphism `e⁻¹ ∘ e'` acts on `det V` by its determinant.
    have ha := congrArg (detLineCongr e) (detLineCongr_apply_eq_det_smul (e'.trans e.symm) a)
    rw [detLineCongr_trans, LinearEquiv.trans_apply, map_smul, ← detLineCongr_symm,
      LinearEquiv.apply_symm_apply] at ha
    rw [LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul, ha, TensorProduct.smul_tmul']
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', smul_add]

/-- Negation of a free module acts on its determinant line by `(-1) ^ finrank R V`. -/
theorem detLineCongr_neg_apply [Module.Free R V] (x : detLine R V) :
    detLineCongr (LinearEquiv.neg R : V ≃ₗ[R] V) x = (-1 : R) ^ finrank R V • x := by
  rw [detLineCongr_apply_eq_det_smul, ← LinearEquiv.coe_det,
    LinearEquiv.det_eq_pow_of_forall_eq_smul _ (-1) fun x ↦ by simp, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]

/-- The dual of the action of the inverse of an automorphism `e` of a free module on its
determinant line is multiplication by `det e⁻¹`. -/
theorem detLineCongr_symm_dualMap_apply_eq_det_symm_smul [Module.Free R W] (e : W ≃ₗ[R] W)
    (φ : Dual R (detLine R W)) :
    e.detLineCongr.symm.dualMap φ = LinearMap.det (e.symm : W →ₗ[R] W) • φ := by
  refine LinearMap.ext fun y ↦ ?_
  rw [dualMap_apply, detLineCongr_symm, detLineCongr_apply_eq_det_smul, _root_.map_smul,
    LinearMap.smul_apply]

/-- An automorphism `e` of a free module `W` acts on `X ⊗ (det W)^*` through the dual factor by
multiplication by `det e⁻¹`. -/
theorem lTensor_detLineCongr_symm_dualMap_apply [Module.Free R W] {X : Type*} [AddCommGroup X]
    [Module R X] (e : W ≃ₗ[R] W) (z : X ⊗[R] Dual R (detLine R W)) :
    e.detLineCongr.symm.dualMap.lTensor X z = LinearMap.det (e.symm : W →ₗ[R] W) • z := by
  induction z using TensorProduct.inductionOn with
  | tmul x φ =>
    rw [lTensor_tmul, detLineCongr_symm_dualMap_apply_eq_det_symm_smul, TensorProduct.tmul_smul]
  | add a b ha hb => rw [map_add, ha, hb, smul_add]

/-- Automorphisms `e` of `V` and `e'` of `W` act on `det V ⊗ (det W)^*` by multiplication by
`det e * (det e')⁻¹`. -/
theorem tensorProductCongr_detLineCongr_apply_eq_det_smul [Module.Free R V] [Module.Free R W]
    (e : V ≃ₗ[R] V) (e' : W ≃ₗ[R] W) (z : detLine R V ⊗[R] Dual R (detLine R W)) :
    TensorProduct.congr e.detLineCongr e'.detLineCongr.symm.dualMap z =
      (LinearEquiv.det e * (LinearEquiv.det e')⁻¹) • z := by
  induction z using TensorProduct.inductionOn with
  | tmul x φ =>
    rw [TensorProduct.congr_tmul, detLineCongr_apply_eq_det_smul,
      detLineCongr_symm_dualMap_apply_eq_det_symm_smul, ← LinearEquiv.coe_det,
      ← LinearEquiv.coe_det, LinearEquiv.det_symm, map_inv]
    simp only [Units.smul_def, Units.val_mul, TensorProduct.smul_tmul_smul]
  | add a b ha hb => rw [map_add, ha, hb, smul_add]

section TensorProductCongr

variable {V' W' W'' : Type*} [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']
  [AddCommGroup W''] [Module R W'']

/-- The inverse of the transport of `det V ⊗ (det W)^*` along isomorphisms `e : V ≃ V'` and
`e' : W ≃ W'` is the transport along their inverses. -/
theorem tensorProductCongr_detLineCongr_symm (e : V ≃ₗ[R] V') (e' : W ≃ₗ[R] W') :
    (TensorProduct.congr e.detLineCongr e'.detLineCongr.symm.dualMap).symm =
      TensorProduct.congr e.symm.detLineCongr e'.symm.detLineCongr.symm.dualMap := by
  rw [TensorProduct.congr_symm, dualMap_symm, symm_symm, detLineCongr_symm, detLineCongr_symm,
    symm_symm]

/-- The transport of `det V ⊗ (det W)^*` along composites of isomorphisms is the composite of the
transports. -/
theorem tensorProductCongr_detLineCongr_trans (e₁ : V ≃ₗ[R] V') (e₂ : V' ≃ₗ[R] U)
    (e₁' : W ≃ₗ[R] W') (e₂' : W' ≃ₗ[R] W'') :
    (TensorProduct.congr e₁.detLineCongr e₁'.detLineCongr.symm.dualMap).trans
        (TensorProduct.congr e₂.detLineCongr e₂'.detLineCongr.symm.dualMap) =
      TensorProduct.congr (e₁.trans e₂).detLineCongr (e₁'.trans e₂').detLineCongr.symm.dualMap := by
  rw [← TensorProduct.congr_trans, detLineCongr_trans, detLineCongr_trans, trans_symm,
    ← dualMap_trans]

end TensorProductCongr

end LinearEquiv

namespace TauCeti

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The determinant line of a module of rank zero is `R`: the empty exterior product goes to `1`
(`TauCeti.detLineEquivOfFinrankEqZero_ιMulti`). -/
def detLineEquivOfFinrankEqZero (h : finrank R V = 0) : detLine R V ≃ₗ[R] R :=
  (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· V) h)).trans (exteriorPower.zeroEquiv R V)

@[simp]
theorem detLineEquivOfFinrankEqZero_ιMulti (h : finrank R V = 0) (v : Fin (finrank R V) → V) :
    detLineEquivOfFinrankEqZero h (exteriorPower.ιMulti R _ v) = 1 := by
  rw [detLineEquivOfFinrankEqZero, LinearEquiv.trans_apply, exteriorPower.ofEq_ιMulti h,
    exteriorPower.zeroEquiv_ιMulti]

/-- The inverse sends `1` to the empty exterior product, the canonical generator of the
determinant line of a rank-zero module. -/
@[simp]
theorem detLineEquivOfFinrankEqZero_symm_one (h : finrank R V = 0) :
    (detLineEquivOfFinrankEqZero h).symm 1 = exteriorPower.ιMulti R _ (Fin.elim0 ∘ Fin.cast h) := by
  rw [LinearEquiv.symm_apply_eq, detLineEquivOfFinrankEqZero_ιMulti]

/-- The determinant line of a module of rank zero is spanned by the empty exterior product: every
element `x` is `detLineEquivOfFinrankEqZero h x` times it. -/
theorem detLineEquivOfFinrankEqZero_smul_ιMulti (h : finrank R V = 0) (x : detLine R V)
    (v : Fin (finrank R V) → V) :
    detLineEquivOfFinrankEqZero h x • exteriorPower.ιMulti R _ v = x :=
  (detLineEquivOfFinrankEqZero h).injective (by simp)

/-- A module of rank one is its own determinant line: the vector `v` goes to the exterior product
of the one-term family `v`. -/
def detLineEquivOfFinrankEqOne (h : finrank R V = 1) : V ≃ₗ[R] detLine R V :=
  (exteriorPower.oneEquiv R V).symm.trans (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· V) h.symm))

/-- In the exterior algebra, the element of the determinant line of a module of rank one given by
`v` is the exterior product of the one-term family `v`. -/
@[simp]
theorem coe_detLineEquivOfFinrankEqOne (h : finrank R V = 1) (v : V) :
    (detLineEquivOfFinrankEqOne h v : ExteriorAlgebra R V) =
      ExteriorAlgebra.ιMulti R 1 fun _ ↦ v := by
  simp [detLineEquivOfFinrankEqOne, exteriorPower.oneEquiv_symm_apply]

/-- Isomorphisms of modules of rank one are their own maps of determinant lines. -/
@[simp]
theorem detLineCongr_detLineEquivOfFinrankEqOne {W : Type*} [AddCommGroup W] [Module R W]
    (hV : finrank R V = 1) (hW : finrank R W = 1) (e : V ≃ₗ[R] W) (v : V) :
    e.detLineCongr (detLineEquivOfFinrankEqOne hV v) = detLineEquivOfFinrankEqOne hW (e v) :=
  Subtype.ext ((LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti e
    (coe_detLineEquivOfFinrankEqOne hV v)).trans (coe_detLineEquivOfFinrankEqOne hW (e v)).symm)

/-- An exterior product of `n` vectors, with `n = dim V` not necessarily definitionally, is an
element of the determinant line `det V`. -/
theorem exists_detLine_coe_eq_ιMulti {n : ℕ} (hn : finrank R V = n) (a : Fin n → V) :
    ∃ γ : detLine R V, (γ : _root_.ExteriorAlgebra R V) = _root_.ExteriorAlgebra.ιMulti R n a :=
  ⟨_, exteriorPower.coe_ιMulti_comp_cast hn a⟩

section Field

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- An exterior product of `dim W` linearly independent vectors is a nonzero element of the
determinant line `det W`, at which some functional takes the value `1`. -/
theorem exists_detLine_coe_eq_ιMulti_and_apply_eq_one {n : ℕ} (hn : finrank K W = n)
    {a : Fin n → W} (ha : LinearIndependent K a) :
    ∃ (γ : detLine K W) (ξ : Dual K (detLine K W)),
      (γ : _root_.ExteriorAlgebra K W) = _root_.ExteriorAlgebra.ιMulti K n a ∧ ξ γ = 1 := by
  have hγ : exteriorPower.ιMulti K _ (a ∘ Fin.cast hn) ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff _).2 (ha.comp _ (Fin.cast_injective hn))
  obtain ⟨ξ, hξ⟩ := Projective.exists_dual_eq_one K hγ
  exact ⟨_, ξ, exteriorPower.coe_ιMulti_comp_cast hn a, hξ⟩

end Field

end TauCeti

namespace LinearMap

section DetLineMap

open TauCeti

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- In rank zero, where both determinant lines are identified with `R` by
`TauCeti.detLineEquivOfFinrankEqZero`, the map induced by any `f` is the identity: it preserves the
empty generator. -/
theorem detLineEquivOfFinrankEqZero_detLineMap (f : V →ₗ[R] W) (h : finrank R V = finrank R W)
    (hV : finrank R V = 0) (hW : finrank R W = 0) (x : detLine R V) :
    detLineEquivOfFinrankEqZero hW (f.detLineMap h x) = detLineEquivOfFinrankEqZero hV x := by
  obtain ⟨v⟩ : Nonempty (Fin (finrank R V) → V) := ⟨fun i => (Fin.cast hV i).elim0⟩
  conv_lhs => rw [← detLineEquivOfFinrankEqZero_smul_ιMulti hV x v, map_smul, map_smul,
    detLineMap_ιMulti, detLineEquivOfFinrankEqZero_ιMulti]
  rw [smul_eq_mul, mul_one]

end DetLineMap

section Field

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- Between finite-dimensional spaces over a field, the map of determinant lines induced by `f`
is bijective exactly when `f` is. -/
theorem detLineMap_bijective_iff (f : V →ₗ[K] W) (h : finrank K V = finrank K W) :
    Function.Bijective (f.detLineMap h) ↔ Function.Bijective f := by
  let b := Module.finBasis K V
  have hV : finrank K (TauCeti.detLine K V) = 1 := TauCeti.finrank_detLine K V
  have hW : finrank K (TauCeti.detLine K W) = 1 := TauCeti.finrank_detLine K W
  have : FiniteDimensional K (TauCeti.detLine K V) := Module.finite_of_finrank_eq_succ hV
  have : FiniteDimensional K (TauCeti.detLine K W) := Module.finite_of_finrank_eq_succ hW
  have hf := LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := f)
  -- Between lines, `det f` is bijective iff it does not kill the generator `b₁ ∧ ⋯ ∧ bₙ`, whose
  -- image is the exterior product of the `f bᵢ`.
  have key : Function.Bijective (f.detLineMap h) ↔
      LinearIndependent K (f ∘ b ∘ Fin.cast h.symm) := by
    rw [← exteriorPower.ιMulti_ne_zero_iff, ← detLineMap_ιMulti f h]
    refine ⟨fun hd h0 => ?_, fun hne => ?_⟩
    · exact (exteriorPower.ιMulti_ne_zero_iff _).2 b.linearIndependent
        (hd.1 (h0.trans (map_zero _).symm))
    · have hs : Function.Surjective (f.detLineMap h) :=
        surjective_of_ne_zero_of_finrank_eq_one hW fun h0 => hne (by rw [h0, LinearMap.zero_apply])
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hV.trans hW.symm)).2 hs,
        hs⟩
  rw [key]
  refine ⟨fun hl => ?_, fun hb => ?_⟩
  · have hsurj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, eq_top_iff,
        ← hl.span_eq_top_of_card_eq_finrank' (by simp), Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    exact ⟨hf.2 hsurj, hsurj⟩
  · exact (b.linearIndependent.map' f (LinearMap.ker_eq_bot.2 hb.1)).comp _
      (Fin.cast_injective _)

/-- A map of determinant lines induced by a map that is not bijective is zero: between lines, a
nonzero map is bijective, and then so is the map it is induced by
(`LinearMap.detLineMap_bijective_iff`). -/
theorem detLineMap_eq_zero_of_not_bijective {f : V →ₗ[K] W} (h : finrank K V = finrank K W)
    (hf : ¬ Function.Bijective f) : f.detLineMap h = 0 := by
  by_contra hne
  have hV := TauCeti.finrank_detLine K V
  have hW := TauCeti.finrank_detLine K W
  have : FiniteDimensional K (TauCeti.detLine K V) := Module.finite_of_finrank_eq_succ hV
  have : FiniteDimensional K (TauCeti.detLine K W) := Module.finite_of_finrank_eq_succ hW
  have hs := surjective_of_ne_zero_of_finrank_eq_one hW hne
  exact hf ((detLineMap_bijective_iff f h).1
    ⟨(injective_iff_surjective_of_finrank_eq_finrank (hV.trans hW.symm)).2 hs, hs⟩)

end Field

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

variable (f : M →ₗ[R] N) in
/-- The **determinant line** `det (ker f) ⊗ (det (coker f))^*` of a linear map `f : M → N`, where
the cokernel is `N ⧸ range f`. When kernel and cokernel are finite-dimensional vector spaces it is
a line (`LinearMap.finrank_detLine`). -/
abbrev detLine : Type _ :=
  TauCeti.detLine R (ker f) ⊗[R] Dual R (TauCeti.detLine R (N ⧸ range f))

section CommRing

variable {M' N' M'' N'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  [AddCommGroup M''] [Module R M''] [AddCommGroup N''] [Module R N''] {f : M →ₗ[R] N}

/-- The kernel of an injective linear map has rank zero. -/
theorem finrank_ker_eq_zero_of_injective [Nontrivial R] (hf : Function.Injective f) :
    finrank R (ker f) = 0 :=
  have : Subsingleton (ker f) := Submodule.subsingleton_iff_eq_bot.mpr (ker_eq_bot.mpr hf)
  finrank_zero_of_subsingleton

/-- The cokernel of a surjective linear map has rank zero. -/
theorem finrank_quotient_range_eq_zero_of_surjective [Nontrivial R] (hf : Function.Surjective f) :
    finrank R (N ⧸ range f) = 0 :=
  have : Subsingleton (N ⧸ range f) :=
    Submodule.Quotient.subsingleton_iff.mpr (range_eq_top.mpr hf)
  finrank_zero_of_subsingleton

/-- The determinant line of a surjective linear map is the determinant line of its kernel. The
cokernel is zero, so the dual of its determinant line is `R`, through evaluation at the empty
exterior product; the isomorphism sends `x ⊗ φ` to `φ (∧ ∅) • x`
(`LinearMap.detLineEquivOfSurjective_tmul_ιMulti`). -/
def detLineEquivOfSurjective [Nontrivial R] (hf : Function.Surjective f) :
    f.detLine ≃ₗ[R] TauCeti.detLine R (ker f) :=
  (TensorProduct.congr (LinearEquiv.refl R _)
      ((TauCeti.detLineEquivOfFinrankEqZero
          (finrank_quotient_range_eq_zero_of_surjective hf)).symm.dualMap.trans
        (ringLmapEquivSelf R R R))).trans
    (TensorProduct.rid R _)

/-- The cokernel of a surjective map is zero, so every family `w` indexed by `Fin 0` gives the
empty exterior product, at which the functional `φ` is evaluated. -/
theorem detLineEquivOfSurjective_tmul_ιMulti [Nontrivial R] (hf : Function.Surjective f)
    (x : TauCeti.detLine R (ker f)) (φ : Dual R (TauCeti.detLine R (N ⧸ range f)))
    (w : Fin (finrank R (N ⧸ range f)) → N ⧸ range f) :
    detLineEquivOfSurjective hf (x ⊗ₜ φ) = φ (exteriorPower.ιMulti R _ w) • x := by
  simp only [detLineEquivOfSurjective, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.rid_tmul, ringLmapEquivSelf_apply,
    LinearEquiv.dualMap_apply]
  congr 2
  rw [LinearEquiv.symm_apply_eq, TauCeti.detLineEquivOfFinrankEqZero_ιMulti]

/-- The inverse sends `x` to `x ⊗ φ`, for any functional `φ` taking the value `1` on the empty
exterior product of the cokernel. -/
theorem detLineEquivOfSurjective_symm_apply [Nontrivial R] (hf : Function.Surjective f)
    (x : TauCeti.detLine R (ker f)) (φ : Dual R (TauCeti.detLine R (N ⧸ range f)))
    (w : Fin (finrank R (N ⧸ range f)) → N ⧸ range f) (hφ : φ (exteriorPower.ιMulti R _ w) = 1) :
    (detLineEquivOfSurjective hf).symm x = x ⊗ₜ φ := by
  rw [LinearEquiv.symm_apply_eq, detLineEquivOfSurjective_tmul_ιMulti hf x φ w, hφ, one_smul]

/-- The determinant line of a bijective linear map is `R`: it is the determinant line of the kernel
(`LinearMap.detLineEquivOfSurjective`), which is zero, so its determinant line is spanned by the
empty exterior product. The isomorphism sends `1 ⊗ φ` to the value of `φ` on the empty exterior
product of the cokernel (`LinearMap.detLineEquivOfBijective_tmul_ιMulti`). -/
def detLineEquivOfBijective [Nontrivial R] (hf : Function.Bijective f) : f.detLine ≃ₗ[R] R :=
  (detLineEquivOfSurjective hf.2).trans
    (TauCeti.detLineEquivOfFinrankEqZero (finrank_ker_eq_zero_of_injective hf.1))

/-- The cokernel of a bijective map is zero, so every family `w` indexed by `Fin 0` gives the empty
exterior product, at which the functional `φ` is evaluated. -/
theorem detLineEquivOfBijective_tmul_ιMulti [Nontrivial R] (hf : Function.Bijective f)
    (v : Fin (finrank R (ker f)) → ker f)
    (φ : Dual R (TauCeti.detLine R (N ⧸ range f)))
    (w : Fin (finrank R (N ⧸ range f)) → N ⧸ range f) :
    detLineEquivOfBijective hf (exteriorPower.ιMulti R _ v ⊗ₜ φ) =
      φ (exteriorPower.ιMulti R _ w) := by
  rw [detLineEquivOfBijective, LinearEquiv.trans_apply,
    detLineEquivOfSurjective_tmul_ιMulti hf.2 _ _ w, map_smul,
    TauCeti.detLineEquivOfFinrankEqZero_ιMulti, smul_eq_mul, mul_one]

/-- The inverse sends `1` to `v ⊗ φ`, for the empty exterior product `v` of the kernel and any
functional `φ` taking the value `1` on the empty exterior product of the cokernel. -/
theorem detLineEquivOfBijective_symm_one [Nontrivial R] (hf : Function.Bijective f)
    (v : Fin (finrank R (ker f)) → ker f) (φ : Dual R (TauCeti.detLine R (N ⧸ range f)))
    (w : Fin (finrank R (N ⧸ range f)) → N ⧸ range f) (hφ : φ (exteriorPower.ιMulti R _ w) = 1) :
    (detLineEquivOfBijective hf).symm 1 = exteriorPower.ιMulti R _ v ⊗ₜ φ := by
  rw [LinearEquiv.symm_apply_eq, detLineEquivOfBijective_tmul_ιMulti hf v φ w, hφ]

/-- The inverse sends `1` to the empty exterior product of the kernel tensored with the
trivialization `TauCeti.detLineEquivOfFinrankEqZero` of the determinant line of the cokernel. -/
theorem detLineEquivOfBijective_symm_one_eq_ιMulti_tmul [Nontrivial R]
    (hf : Function.Bijective f) :
    (detLineEquivOfBijective hf).symm 1 = exteriorPower.ιMulti R _ 0 ⊗ₜ
      (TauCeti.detLineEquivOfFinrankEqZero
        (finrank_quotient_range_eq_zero_of_surjective hf.2)).toLinearMap :=
  detLineEquivOfBijective_symm_one hf 0 _ 0 (TauCeti.detLineEquivOfFinrankEqZero_ιMulti _ _)

variable {g : M' →ₗ[R] N'} in
/-- The isomorphism of determinant lines `det f ≃ det g` induced by linear isomorphisms
`e₁ : ker f ≃ ker g` of kernels and `e₂ : coker f ≃ coker g` of cokernels. It is the tensor
product of the isomorphism of kernel determinant lines induced by `e₁` and the dual of the inverse
of the isomorphism of cokernel determinant lines induced by `e₂`
(`LinearMap.detLineCongrKerCoker_tmul`). The isomorphisms need not come from a commuting square of
the ambient spaces; for instance `f` and `g` may act on spaces of different dimensions. -/
def detLineCongrKerCoker (e₁ : ker f ≃ₗ[R] ker g) (e₂ : (N ⧸ range f) ≃ₗ[R] (N' ⧸ range g)) :
    f.detLine ≃ₗ[R] g.detLine :=
  TensorProduct.congr (LinearEquiv.detLineCongr e₁) (LinearEquiv.detLineCongr e₂).symm.dualMap

variable {g : M' →ₗ[R] N'} in
/-- `LinearMap.detLineCongrKerCoker` is the tensor product of the isomorphisms of the kernel
determinant lines and of the duals of the cokernel determinant lines. -/
theorem detLineCongrKerCoker_def (e₁ : ker f ≃ₗ[R] ker g)
    (e₂ : (N ⧸ range f) ≃ₗ[R] (N' ⧸ range g)) :
    detLineCongrKerCoker e₁ e₂ =
      TensorProduct.congr (LinearEquiv.detLineCongr e₁)
        (LinearEquiv.detLineCongr e₂).symm.dualMap :=
  (rfl)

variable {g : M' →ₗ[R] N'} in
@[simp]
theorem detLineCongrKerCoker_tmul (e₁ : ker f ≃ₗ[R] ker g)
    (e₂ : (N ⧸ range f) ≃ₗ[R] (N' ⧸ range g)) (x : TauCeti.detLine R (ker f))
    (φ : Dual R (TauCeti.detLine R (N ⧸ range f))) :
    detLineCongrKerCoker e₁ e₂ (x ⊗ₜ φ) =
      LinearEquiv.detLineCongr e₁ x ⊗ₜ (φ ∘ₗ (LinearEquiv.detLineCongr e₂).symm.toLinearMap) :=
  (rfl)

/-- The isomorphism induced by the identities of kernel and cokernel is the identity. -/
@[simp]
theorem detLineCongrKerCoker_refl :
    detLineCongrKerCoker (LinearEquiv.refl R (ker f)) (LinearEquiv.refl R (N ⧸ range f)) =
      LinearEquiv.refl R f.detLine :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x φ ↦ by simp)

variable {g : M' →ₗ[R] N'} {k : M'' →ₗ[R] N''} in
/-- The isomorphism induced by composites of isomorphisms of kernels and cokernels is the
composite of the induced isomorphisms. -/
theorem detLineCongrKerCoker_trans (e₁ : ker f ≃ₗ[R] ker g)
    (e₂ : (N ⧸ range f) ≃ₗ[R] (N' ⧸ range g)) (e₁' : ker g ≃ₗ[R] ker k)
    (e₂' : (N' ⧸ range g) ≃ₗ[R] (N'' ⧸ range k)) :
    detLineCongrKerCoker (e₁.trans e₁') (e₂.trans e₂') =
      (detLineCongrKerCoker e₁ e₂).trans (detLineCongrKerCoker e₁' e₂') :=
  (LinearEquiv.tensorProductCongr_detLineCongr_trans e₁ e₁' e₂ e₂').symm

variable {g : M' →ₗ[R] N'} in
/-- The inverse of the isomorphism induced by isomorphisms of kernels and cokernels is induced by
their inverses. -/
@[simp]
theorem detLineCongrKerCoker_symm (e₁ : ker f ≃ₗ[R] ker g)
    (e₂ : (N ⧸ range f) ≃ₗ[R] (N' ⧸ range g)) :
    (detLineCongrKerCoker e₁ e₂).symm = detLineCongrKerCoker e₁.symm e₂.symm :=
  LinearEquiv.tensorProductCongr_detLineCongr_symm e₁ e₂

variable {g : M' →ₗ[R] N'} in
/-- The isomorphism of determinant lines induced by isomorphisms of kernels and cokernels is
compatible with the trivializations of the determinant lines of bijective maps. -/
theorem detLineEquivOfBijective_detLineCongrKerCoker [Nontrivial R] (hf : Function.Bijective f)
    (hg : Function.Bijective g) (e₁ : ker f ≃ₗ[R] ker g)
    (e₂ : (N ⧸ range f) ≃ₗ[R] (N' ⧸ range g)) (x : f.detLine) :
    detLineEquivOfBijective hg (detLineCongrKerCoker e₁ e₂ x) = detLineEquivOfBijective hf x := by
  have hker := finrank_ker_eq_zero_of_injective hf.1
  have hcoker := finrank_quotient_range_eq_zero_of_surjective hg.2
  let w : Fin (finrank R (N' ⧸ range g)) → N' ⧸ range g := fun i ↦ (Fin.cast hcoker i).elim0
  induction x using TensorProduct.inductionOn with
  | tmul a φ =>
    -- A rank-zero determinant line is spanned by the empty exterior product.
    rw [← TauCeti.detLineEquivOfFinrankEqZero_smul_ιMulti hker a (Fin.elim0 ∘ Fin.cast hker)]
    simp only [← TensorProduct.smul_tmul', map_smul, detLineCongrKerCoker_tmul,
      LinearEquiv.detLineCongr_ιMulti]
    rw [detLineEquivOfBijective_tmul_ιMulti hg _ _ w,
      detLineEquivOfBijective_tmul_ιMulti hf _ _ (e₂.symm ∘ w ∘ Fin.cast e₂.finrank_eq)]
    simp [Function.comp_def]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The transport of determinant lines along a commuting square `g ∘ e₁ = e₂ ∘ f` of linear maps
with `e₁` and `e₂` linear isomorphisms. It is the isomorphism of determinant lines induced by the
restriction of `e₁` to kernels and the map of cokernels induced by `e₂`
(`LinearMap.detLineCongr_tmul`). -/
def detLineCongr (f : M →ₗ[R] N) {g : M' →ₗ[R] N'} (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) : f.detLine ≃ₗ[R] g.detLine :=
  detLineCongrKerCoker
    (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h))
    (Submodule.Quotient.equiv _ _ e₂ (f.map_range_eq_range_of_comp_eq e₁.surjective h))

@[simp]
theorem detLineCongr_tmul (f : M →ₗ[R] N) {g : M' →ₗ[R] N'} (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (x : TauCeti.detLine R (ker f)) (φ : Dual R (TauCeti.detLine R (N ⧸ range f))) :
    f.detLineCongr e₁ e₂ h (x ⊗ₜ φ) =
      LinearEquiv.detLineCongr
          (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)) x ⊗ₜ
        (φ ∘ₗ (LinearEquiv.detLineCongr (Submodule.Quotient.equiv _ _ e₂
          (f.map_range_eq_range_of_comp_eq e₁.surjective h))).symm.toLinearMap) :=
  (rfl)

/-- **Transport between surjective maps, on kernels.** For surjective `f` and `g` and a commuting
square `g ∘ e₁ = e₂ ∘ f` of linear isomorphisms, the transport of determinant lines along the
square (`LinearMap.detLineCongr`), read on kernels through `LinearMap.detLineEquivOfSurjective`, is
the transport of the kernel line along the restriction of `e₁` to kernels: the cokernels are zero
and contribute nothing. -/
theorem detLineEquivOfSurjective_detLineCongr [Nontrivial R] {g : M' →ₗ[R] N'}
    (hf : Function.Surjective f) (hg : Function.Surjective g) (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (y : f.detLine) :
    detLineEquivOfSurjective hg (f.detLineCongr e₁ e₂ h y) =
      LinearEquiv.detLineCongr
        (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h))
        (detLineEquivOfSurjective hf y) := by
  obtain ⟨x, rfl⟩ := (detLineEquivOfSurjective hf).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, detLineEquivOfSurjective_symm_apply hf x _ 0
      (TauCeti.detLineEquivOfFinrankEqZero_ιMulti
        (finrank_quotient_range_eq_zero_of_surjective hf) 0), detLineCongr_tmul,
    detLineEquivOfSurjective_tmul_ιMulti hg _ _ 0]
  simp [LinearEquiv.detLineCongr_symm, TauCeti.detLineEquivOfFinrankEqZero_ιMulti]

/-- `LinearMap.detLineEquivOfSurjective_detLineCongr` for the inverse of the identification of
`det f` with the determinant line of `ker f`. -/
theorem detLineCongr_detLineEquivOfSurjective_symm [Nontrivial R] {g : M' →ₗ[R] N'}
    (hf : Function.Surjective f) (hg : Function.Surjective g) (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (x : TauCeti.detLine R (ker f)) :
    f.detLineCongr e₁ e₂ h ((detLineEquivOfSurjective hf).symm x) =
      (detLineEquivOfSurjective hg).symm (LinearEquiv.detLineCongr
        (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)) x) := by
  rw [LinearEquiv.eq_symm_apply, detLineEquivOfSurjective_detLineCongr hf hg,
    LinearEquiv.apply_symm_apply]

/-- Transport along a commuting square is the isomorphism induced by the restriction of `e₁` to
kernels and the map of cokernels induced by `e₂`. -/
theorem detLineCongr_eq_detLineCongrKerCoker (f : M →ₗ[R] N) {g : M' →ₗ[R] N'}
    (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    f.detLineCongr e₁ e₂ h = detLineCongrKerCoker
      (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h))
      (Submodule.Quotient.equiv _ _ e₂ (f.map_range_eq_range_of_comp_eq e₁.surjective h)) := by
  rw [detLineCongr]

/-- Transport of determinant lines along a commuting square is the tensor product of the transport
of the kernel line and the dual of the inverse transport of the cokernel line. -/
theorem toLinearMap_detLineCongr (f : M →ₗ[R] N) {g : M' →ₗ[R] N'} (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    (f.detLineCongr e₁ e₂ h).toLinearMap = TensorProduct.map
      (LinearEquiv.detLineCongr (e₁.ofSubmodules _ _
        (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h))).toLinearMap
      (LinearEquiv.detLineCongr (Submodule.Quotient.equiv _ _ e₂
        (f.map_range_eq_range_of_comp_eq e₁.surjective h))).symm.dualMap.toLinearMap :=
  TensorProduct.toLinearMap_congr _ _

/-- The transport of determinant lines along a commuting square `g ∘ e₁ = e₂ ∘ f` is the tensor
product of the isomorphism of kernel determinant lines induced by the restriction of `e₁` and the
dual of the inverse of the isomorphism of cokernel determinant lines induced by `e₂`. -/
theorem detLineCongr_eq_congr (f : M →ₗ[R] N) {g : M' →ₗ[R] N'} (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    f.detLineCongr e₁ e₂ h = TensorProduct.congr
      (LinearEquiv.detLineCongr
        (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)))
      (LinearEquiv.detLineCongr (Submodule.Quotient.equiv _ _ e₂
        (f.map_range_eq_range_of_comp_eq e₁.surjective h))).symm.dualMap :=
  (rfl)

/-- Transport along the identity square is the identity. -/
@[simp]
theorem detLineCongr_refl :
    f.detLineCongr (LinearEquiv.refl R M) (LinearEquiv.refl R N)
      (by rw [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_toLinearMap, comp_id, id_comp]) =
      LinearEquiv.refl R _ := by
  have hk : (LinearEquiv.refl R M).ofSubmodules (ker f) (ker f)
      (f.map_ker_eq_ker_of_comp_eq (LinearEquiv.refl R M).surjective
        (LinearEquiv.refl R N).injective (by simp)) =
        LinearEquiv.refl R _ := by
    ext x
    simp only [LinearEquiv.ofSubmodules_apply, LinearEquiv.refl_apply]
  have hc : Submodule.Quotient.equiv (range f) (range f) (LinearEquiv.refl R N)
      (f.map_range_eq_range_of_comp_eq (LinearEquiv.refl R M).surjective (by simp)) =
        LinearEquiv.refl R _ := by
    rw [Submodule.Quotient.equiv_refl]
    exact LinearEquiv.toLinearMap_injective (Submodule.linearMap_qext _ (by ext; simp))
  refine LinearEquiv.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x φ =>
    rw [detLineCongr_tmul, hk, hc]
    simp
  | add a b ha hb => rw [map_add, ha, hb, map_add]

/-- Transport along the composite of two commuting squares is the composite of the transports. -/
theorem detLineCongr_trans (f : M →ₗ[R] N) {g : M' →ₗ[R] N'} {k : M'' →ₗ[R] N''} (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (e₁' : M' ≃ₗ[R] M'')
    (e₂' : N' ≃ₗ[R] N'') (h' : k ∘ₗ e₁'.toLinearMap = e₂'.toLinearMap ∘ₗ g) :
    f.detLineCongr (e₁.trans e₁') (e₂.trans e₂') (comp_trans_eq_of_comp_eq h h') =
      (f.detLineCongr e₁ e₂ h).trans (g.detLineCongr e₁' e₂' h') := by
  have h'' := comp_trans_eq_of_comp_eq h h'
  have hk : (e₁.trans e₁').ofSubmodules _ _
      (f.map_ker_eq_ker_of_comp_eq (e₁.trans e₁').surjective (e₂.trans e₂').injective h'') =
      (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)).trans
        (e₁'.ofSubmodules _ _ (g.map_ker_eq_ker_of_comp_eq e₁'.surjective e₂'.injective h')) := by
    ext x
    simp only [LinearEquiv.ofSubmodules_apply, LinearEquiv.trans_apply]
  have hc := Submodule.Quotient.equiv_trans _ _ _ e₂ e₂'
    (f.map_range_eq_range_of_comp_eq e₁.surjective h)
    (g.map_range_eq_range_of_comp_eq e₁'.surjective h')
    (f.map_range_eq_range_of_comp_eq (e₁.trans e₁').surjective h'')
  refine LinearEquiv.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x φ =>
    simp [hk, hc, comp_assoc]
  | add a b ha hb => rw [map_add, ha, hb, map_add]

/-- Transport along the inverse of a commuting square is the inverse of the transport. -/
@[simp]
theorem detLineCongr_symm (f : M →ₗ[R] N) {g : M' →ₗ[R] N'} (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    (f.detLineCongr e₁ e₂ h).symm = g.detLineCongr e₁.symm e₂.symm
      (by rw [LinearEquiv.comp_toLinearMap_symm_eq, comp_assoc, h,
        LinearEquiv.eq_toLinearMap_symm_comp]) := by
  refine LinearEquiv.ext fun z ↦ ?_
  rw [LinearEquiv.symm_apply_eq, ← LinearEquiv.trans_apply, ← detLineCongr_trans]
  simp

/-- The identification of the determinant lines of equal linear maps `f = g`: transport along the
commuting square of identities. -/
def detLineCongrOfEq {g : M →ₗ[R] N} (h : f = g) : f.detLine ≃ₗ[R] g.detLine :=
  f.detLineCongr (LinearEquiv.refl R M) (LinearEquiv.refl R N)
    (by rw [h, LinearEquiv.refl_toLinearMap, LinearEquiv.refl_toLinearMap, comp_id, id_comp])

/-- The identification of the determinant lines of equal maps `f = g` is transport along the
commuting square of identities, so it combines with `detLineCongr_trans` and `detLineCongr_symm`
for other commuting squares. -/
theorem detLineCongrOfEq_eq_detLineCongr {g : M →ₗ[R] N} (h : f = g) :
    detLineCongrOfEq h = f.detLineCongr (LinearEquiv.refl R M) (LinearEquiv.refl R N)
      (by rw [h, LinearEquiv.refl_toLinearMap, LinearEquiv.refl_toLinearMap, comp_id, id_comp]) :=
  (rfl)

/-- Identifying the determinant line of `f` with itself is the identity. -/
@[simp]
theorem detLineCongrOfEq_rfl : detLineCongrOfEq (rfl : f = f) = LinearEquiv.refl R _ :=
  detLineCongr_refl

/-- Identifying the determinant lines of equal maps twice is identifying them once. -/
@[simp]
theorem detLineCongrOfEq_trans {g k : M →ₗ[R] N} (h : f = g) (h' : g = k) :
    (detLineCongrOfEq h).trans (detLineCongrOfEq h') = detLineCongrOfEq (h.trans h') := by
  subst h h'
  simp only [detLineCongrOfEq_rfl, LinearEquiv.refl_trans]

/-- Reversing the identification of the determinant lines of equal maps is the identification in
the other direction. -/
@[simp]
theorem detLineCongrOfEq_symm {g : M →ₗ[R] N} (h : f = g) :
    (detLineCongrOfEq h).symm = detLineCongrOfEq h.symm := by
  subst h
  simp only [detLineCongrOfEq_rfl, LinearEquiv.refl_symm]

/-- Identifying the determinant lines of equal maps `f = g` and back is the identity. -/
@[simp]
theorem detLineCongrOfEq_apply_detLineCongrOfEq {g : M →ₗ[R] N} (h : f = g) (h' : g = f)
    (z : f.detLine) : detLineCongrOfEq h' (detLineCongrOfEq h z) = z := by
  subst h
  simp only [detLineCongrOfEq_rfl, LinearEquiv.refl_apply]

/-- The identification of the determinant lines of equal bijective maps commutes with their
identifications with the scalars. -/
@[simp]
theorem detLineEquivOfBijective_detLineCongrOfEq [Nontrivial R] {g : M →ₗ[R] N} (h : f = g)
    (hg : Function.Bijective g) (z : f.detLine) :
    detLineEquivOfBijective hg (detLineCongrOfEq h z) = detLineEquivOfBijective (h ▸ hg) z := by
  subst h
  simp only [detLineCongrOfEq_rfl, LinearEquiv.refl_apply]

/-- Transport along a commuting square depends only on the isomorphisms `e₁` and `e₂`, not on how
they are written. -/
theorem detLineCongr_congr {g : M' →ₗ[R] N'} {e₁ e₁' : M ≃ₗ[R] M'} {e₂ e₂' : N ≃ₗ[R] N'}
    (he₁ : e₁ = e₁') (he₂ : e₂ = e₂') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (h' : g ∘ₗ e₁'.toLinearMap = e₂'.toLinearMap ∘ₗ f) :
    f.detLineCongr e₁ e₂ h = f.detLineCongr e₁' e₂' h' := by
  subst he₁ he₂
  rfl

/-- Transport along a commuting square followed by the identification of the determinant lines of
equal targets `g = g'` is the identification of the determinant lines of equal sources `f = f'`
followed by transport along the square with the identified maps. -/
theorem detLineCongrOfEq_detLineCongr {f' : M →ₗ[R] N} {g g' : M' →ₗ[R] N'} (hf : f = f')
    (hg : g = g') (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (h' : g' ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f') (z : f.detLine) :
    detLineCongrOfEq hg (f.detLineCongr e₁ e₂ h z) =
      f'.detLineCongr e₁ e₂ h' (detLineCongrOfEq hf z) := by
  subst hf hg
  simp only [detLineCongrOfEq_rfl, LinearEquiv.refl_apply]

/-- Transport along a commuting square of automorphisms `e₁` of `M` and `e₂` of `N` multiplies the
determinant line of `f` by `det k₁ * (det k₂)⁻¹`, where `k₁` and `k₂` are the automorphisms that
`e₁` and `e₂` induce on the kernel and on the cokernel of `f`. -/
theorem detLineCongr_apply_eq_det_smul (f : M →ₗ[R] N) [Module.Free R (ker f)]
    [Module.Free R (N ⧸ range f)] {e₁ : M ≃ₗ[R] M} {e₂ : N ≃ₗ[R] N}
    (h : f ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (z : f.detLine) :
    f.detLineCongr e₁ e₂ h z =
      (LinearEquiv.det
          (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)) *
        (LinearEquiv.det (Submodule.Quotient.equiv _ _ e₂
          (f.map_range_eq_range_of_comp_eq e₁.surjective h)))⁻¹) • z :=
  LinearEquiv.tensorProductCongr_detLineCongr_apply_eq_det_smul _ _ z

/-- Let `e₁` and `e₂` act on the source and target of `f` as multiplication by the same unit `c`.
Transport along the commuting square they form multiplies the determinant line of `f` by
`c ^ ind f`, where `ind f = dim (ker f) - dim (coker f)` is the index of `f`. -/
theorem detLineCongr_apply_of_forall_eq_smul (f : M →ₗ[R] N) [Module.Free R (ker f)]
    [Module.Free R (N ⧸ range f)] {e₁ : M ≃ₗ[R] M} {e₂ : N ≃ₗ[R] N}
    (h : f ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (c : Rˣ) (he₁ : ∀ x, e₁ x = c • x)
    (he₂ : ∀ y, e₂ y = c • y) (z : f.detLine) :
    f.detLineCongr e₁ e₂ h z =
      (c ^ ((finrank R (ker f) : ℤ) - finrank R (N ⧸ range f)) : Rˣ) • z := by
  -- Both induced automorphisms are multiplication by `c`, so their determinants are powers of `c`.
  rw [detLineCongr_apply_eq_det_smul,
    LinearEquiv.det_eq_pow_of_forall_eq_smul _ c fun x ↦ Subtype.ext (by simp [he₁]),
    LinearEquiv.det_eq_pow_of_forall_eq_smul _ c fun y ↦ ?_, zpow_sub, zpow_natCast, zpow_natCast]
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  simp [he₂]

/-- Negation of source and target multiplies the determinant line of `f` by
`(-1) ^ (dim (ker f) + dim (coker f))`, the sign of the parity of the index of `f`. -/
theorem detLineCongr_neg_apply (f : M →ₗ[R] N) [Module.Free R (ker f)]
    [Module.Free R (N ⧸ range f)] (z : f.detLine) :
    f.detLineCongr (LinearEquiv.neg R) (LinearEquiv.neg R) (by ext; simp) z =
      (-1 : R) ^ (finrank R (ker f) + finrank R (N ⧸ range f)) • z := by
  have h : ((-1 : Rˣ) ^ ((finrank R (ker f) : ℤ) - finrank R (N ⧸ range f))) =
      (-1) ^ (finrank R (ker f) + finrank R (N ⧸ range f)) := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, inv_neg_one, ← pow_add]
  rw [detLineCongr_apply_of_forall_eq_smul f _ (-1) (fun x ↦ by simp) (fun y ↦ by simp), h,
    Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

end CommRing

section Monoid

variable {G : Type*} [Monoid G] (f : M →ₗ[R] N)
  {ρ : G →* (M ≃ₗ[R] M)} {σ : G →* (N ≃ₗ[R] N)}
  (h : ∀ g, f ∘ₗ (ρ g).toLinearMap = (σ g).toLinearMap ∘ₗ f)

/-- A pair of actions intertwined by `f` induces an action on its determinant line.
Over a linearly ordered commutative ring, composing with `LinearEquiv.orientationCharacter` gives
the sign representation. -/
def detLineAction : G →* (f.detLine ≃ₗ[R] f.detLine) where
  toFun g := f.detLineCongr (ρ g) (σ g) (h g)
  map_one' := by
    rw [LinearEquiv.one_eq_refl, ← f.detLineCongr_refl]
    exact f.detLineCongr_congr (by rw [map_one, LinearEquiv.one_eq_refl])
      (by rw [map_one, LinearEquiv.one_eq_refl]) _ _
  map_mul' g k := by
    rw [LinearEquiv.mul_eq_trans, ← f.detLineCongr_trans]
    exact f.detLineCongr_congr (by rw [map_mul, LinearEquiv.mul_eq_trans])
      (by rw [map_mul, LinearEquiv.mul_eq_trans]) _ _

@[simp]
theorem detLineAction_apply (g : G) :
    f.detLineAction h g = f.detLineCongr (ρ g) (σ g) (h g) :=
  (rfl)

end Monoid

section Field

variable {K : Type*} [Field K] {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- The determinant line of a linear map between vector spaces is a line. When the kernel is not
finite-dimensional, its determinant line is `⋀[K]^0 (ker f) ≃ K` by the `finrank` convention, and
likewise for the cokernel. -/
theorem finrank_detLine (f : M →ₗ[K] N) :
    finrank K f.detLine = 1 := by
  rw [finrank_tensorProduct, Subspace.dual_finrank_eq, TauCeti.finrank_detLine,
    TauCeti.finrank_detLine]

end Field

section Orientation

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Negation of orientations of the determinant line of `f`, sending an orientation to the opposite
one. This is `Module.Ray`'s negation; instance search does not find it unaided, since it reaches
the additive group structure of the tensor product `f.detLine` only through nested
unification. -/
instance instNegRayDetLine (f : M →ₗ[R] N) : Neg (Module.Ray R f.detLine) :=
  @instNegRay R _ _ _ f.detLine TensorProduct.addCommGroup _

/-- Negation of orientations of the determinant line of `f` is involutive. This is `Module.Ray`'s
involutive negation, supplied for the same reason as `LinearMap.instNegRayDetLine`, so that
`neg_neg` applies to orientations of determinant lines. -/
instance instInvolutiveNegRayDetLine (f : M →ₗ[R] N) :
    InvolutiveNeg (Module.Ray R f.detLine) :=
  @Module.Ray.instInvolutiveNeg R _ _ _ f.detLine TensorProduct.addCommGroup _

/-- Identifying the orientations of the determinant lines of equal maps twice is identifying them
once. -/
@[simp]
theorem map_detLineCongrOfEq_map_detLineCongrOfEq {f g k : M →ₗ[R] N} (h : f = g) (h' : g = k)
    (o : Module.Ray R f.detLine) :
    Module.Ray.map (detLineCongrOfEq h') (Module.Ray.map (detLineCongrOfEq h) o) =
      Module.Ray.map (detLineCongrOfEq (h.trans h')) o := by
  subst h h'
  simp only [detLineCongrOfEq_rfl, Module.Ray.map_refl, Equiv.refl_apply]

/-- On orientations, transport along a commuting square followed by the identification of the
determinant lines of equal targets `g = g'` is the identification of the determinant lines of
equal sources `f = f'` followed by transport along the square with the identified maps. This is
`LinearMap.detLineCongrOfEq_detLineCongr` for rays. -/
theorem map_detLineCongrOfEq_map_detLineCongr {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {f f' : M →ₗ[R] N} {g g' : M' →ₗ[R] N'} (hf : f = f')
    (hg : g = g') (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (h' : g' ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f') (o : Module.Ray R f.detLine) :
    Module.Ray.map (detLineCongrOfEq hg) (Module.Ray.map (f.detLineCongr e₁ e₂ h) o) =
      Module.Ray.map (f'.detLineCongr e₁ e₂ h') (Module.Ray.map (detLineCongrOfEq hf) o) := by
  subst hf hg
  simp only [detLineCongrOfEq_rfl, Module.Ray.map_refl, Equiv.refl_apply]

end Orientation

end LinearMap

end

end
