/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RightTransversal
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Points
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Product
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Section
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.RepresentationTheory.Coinduced.Precomp
public import TauCeti.RepresentationTheory.Intertwining

import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.Algebra.Exact.Pi
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Range

/-!
# Cotensor induction from a subgroup of finite index

Let `H → G` be a homomorphism of affine group schemes over a commutative ring `R`, dual to
`f : C → D`, where `C` is flat over `R`, and let the `R`-points `s i` of `G`, for `i` in a finite
set `ι`, be a right transversal of `H` (`BialgHom.IsRightTransversal`): `G` is the disjoint union of
the cosets `H s i`.
This file describes the representation `TauCeti.Comodule.induced f M` of `G` induced from a
representation `M` of `H`. Its elements are the `M`-valued functions `F` on `G` with
`F(h g) = h • F(g)`, so they are determined by the values `F(s i)`, which are arbitrary.

* As a module, `Ind M` is the direct sum of copies of `M` indexed by `ι`. In particular, if `M`
  is free, then the rank of `Ind M` is `|ι|` times the rank of `M`.
* Let `N → G` be a homomorphism such that `s i n = θ i (n) s i` for homomorphisms `θ i : N → H`, for
  example the inclusion of a normal subgroup of `G` that is contained in `H`. Then the restriction
  of `Ind M` to `N` is the direct sum of the restrictions of `M` along the `θ i`.
* Let `A` be an `R`-algebra with connected spectrum, for example an integral domain. The
  representation of the abstract group `G(A)` on `A ⊗ Ind M` is the representation coinduced from
  that of `H(A)` on `A ⊗ M`. For a general `A` this is false, since a point of `G` in `A` can lie in
  different cosets over the different components of `Spec A`.

## Main definitions

* `TauCeti.Comodule.inducedEquivPi`: the isomorphism `Ind M ≃ (ι → M)`, `F ↦ (F(s i))ᵢ`.
* `TauCeti.Comodule.inducedSingle`: if `s i = 1`, the inclusion `M → Ind M` of the functions which
  are `0` outside `H`, a morphism of representations of `H`.
* `TauCeti.Comodule.inducedPiHom`: the morphism from the restriction of `Ind M` to `N` to the direct
  sum of the restrictions of `M` along the `θ i`.
* `TauCeti.Comodule.inducedPointsEquiv`: induction becomes coinduction on points, if the spectrum of
  `A` is connected.
* `TauCeti.Comodule.inducedPointsCompEquiv`: the same after composition with a homomorphism from a
  group `W` to `G(A)`.

## Main results

* `TauCeti.Comodule.mem_induced_iff_lTensor_restrictMulRight`: the induced functions are those
  that are `h ↦ h • F(s i)` on each coset `H s i`.
* `TauCeti.Comodule.inducedEquivPi_eq_inducedEval`: the value at `s i` is the value at the identity
  of the translate by `s i`.
* `TauCeti.Comodule.exact_inducedMap`: induction preserves exact sequences.
* `TauCeti.Comodule.mem_range_lTensor_induced_iff`: the image of `Ind M ⊗ X'` in `Ind M ⊗ X` is
  described by the values at the `s i`.
* `TauCeti.Comodule.finrank_induced`: the rank of an induced representation.
* `TauCeti.Comodule.inducedEval_surjective`: evaluation at the identity `Ind M → M` is surjective.
* `TauCeti.Comodule.inducedPiHom_bijective`: the restriction of an induced representation.
* `TauCeti.Comodule.inducedPointsHom_bijective`: the points of an induced representation.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3–I.3.4, for induction.
-/

public section

open scoped TensorProduct
open WithConv

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti

namespace Comodule

section Transversal

variable {R C D M ι : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
variable [Bialgebra R D] [AddCommMonoid M] [Module R M] [Finite ι]
variable {f : C →ₐc[R] D} {s : ι → WithConv (C →ₐ[R] R)} (hs : f.IsRightTransversal s)

variable [Comodule R D M] [Module.Flat R C]

variable (M) in
/-- **Induced functions are given by their values at coset representatives.** If `G` is the disjoint
union of the cosets `H s i`, then `F ↦ (F(s i))ᵢ` is an isomorphism from `Ind M` to the families of
elements of `M`. It is `TauCeti.Comodule.inducedEquivTensorProduct` for the decomposition of `G`
into cosets. -/
noncomputable def inducedEquivPi : induced f.toCoalgHom M ≃ₗ[R] (ι → M) := by
  classical
  let := Fintype.ofFinite ι
  exact (inducedEquivTensorProduct hs.bijective_map_comp_comul).trans
    (TensorProduct.piScalarRight R R M ι)

/-- The component of `inducedEquivPi` at `i` is the value at `s i`. -/
@[simp]
theorem inducedEquivPi_apply (F : induced f.toCoalgHom M) (i : ι) :
    inducedEquivPi M hs F i = TensorProduct.lid R M (pointCochain M (s i).ofConv F) := by
  rw [inducedEquivPi, LinearEquiv.trans_apply, inducedEquivTensorProduct_apply]
  induction (F : M ⊗[R] C) with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul m c => simp

/-- The component of `inducedEquivPi` at `i` is the value at the identity of the translate by
`s i`. -/
theorem inducedEquivPi_eq_inducedEval (F : induced f.toCoalgHom M) (i : ι) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    inducedEquivPi M hs F i =
      inducedEval f.toCoalgHom (basePointsRepresentation (H := C) _ (s i) F) := by
  rw [inducedEquivPi_apply, CoalgHom.inducedEval_basePointsRepresentation]

/-- If `s i` is the identity of `G`, then the component of `inducedEquivPi` at `i` is the value at
the identity. -/
theorem inducedEquivPi_eq_inducedEval_of_eq_one (F : induced f.toCoalgHom M) {i : ι}
    (hi : s i = 1) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    inducedEquivPi M hs F i = inducedEval f.toCoalgHom F := by
  rw [inducedEquivPi_eq_inducedEval, hi, map_one, one_apply_eq_self]

/-- The induced function with the values `m i` has the value `m i` at `s i`. -/
@[simp]
theorem lid_pointCochain_inducedEquivPi_symm (m : ι → M) (i : ι) :
    TensorProduct.lid R M
      (pointCochain M (s i).ofConv ((inducedEquivPi M hs).symm m : M ⊗[R] C)) = m i := by
  rw [← inducedEquivPi_apply hs, LinearEquiv.apply_symm_apply]

/-- The induced function with the values `m i` is `h ↦ h • m i` on the coset `H s i`. -/
theorem lTensor_restrictMulRight_inducedEquivPi_symm (m : ι → M) (i : ι) :
    (f.restrictMulRight (s i)).toLinearMap.lTensor M ((inducedEquivPi M hs).symm m : M ⊗[R] C) =
      coact (m i) := by
  rw [lTensor_restrictMulRight_of_mem_induced f (s i) (SetLike.coe_mem _),
    lid_pointCochain_inducedEquivPi_symm]

include hs in
/-- **Induced functions on a disjoint union of cosets.** If `G` is the disjoint union of the cosets
`H s i`, then an `M`-valued function `F` on `G` is induced exactly when it is `h ↦ h • F(s i)` on
each of them. -/
theorem mem_induced_iff_lTensor_restrictMulRight {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔ ∀ i, (f.restrictMulRight (s i)).toLinearMap.lTensor M t =
      coact (TensorProduct.lid R M (pointCochain M (s i).ofConv t)) := by
  refine ⟨fun ht i ↦ lTensor_restrictMulRight_of_mem_induced f (s i) ht, fun h ↦ ?_⟩
  -- `t` is the induced function with the values `t(s i)`.
  let m (i : ι) : M := TensorProduct.lid R M (pointCochain M (s i).ofConv t)
  have ht : t = ((inducedEquivPi M hs).symm m : M ⊗[R] C) := hs.tensor_ext fun i ↦ by
    rw [h, lTensor_restrictMulRight_inducedEquivPi_symm]
  exact ht ▸ SetLike.coe_mem _

/-- The description of induced functions by their values is natural in the comodule `M`. -/
theorem inducedEquivPi_inducedMap {M' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R D M']
    (u : Hom R D M M') (F : induced f.toCoalgHom M) (i : ι) :
    inducedEquivPi M' hs (inducedMap f.toCoalgHom u F) i = u (inducedEquivPi M hs F i) := by
  classical
  let := Fintype.ofFinite ι
  rw [inducedEquivPi, inducedEquivPi, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    inducedEquivTensorProduct_inducedMap, TensorProduct.piScalarRight_rTensor R,
    Function.comp_apply, Hom.coe_toLinearMap]

include hs in
/-- **Induction from a subgroup of finite index is exact.** -/
theorem exact_inducedMap {M' M'' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R D M']
    [AddCommMonoid M''] [Module R M''] [Comodule R D M''] {u : Hom R D M M'} {v : Hom R D M' M''}
    (h : Function.Exact u v) :
    Function.Exact (inducedMap f.toCoalgHom u) (inducedMap f.toCoalgHom v) := by
  -- Induction applies a morphism to the values at the points `s i`.
  rw [← Hom.coe_toLinearMap, ← Hom.coe_toLinearMap] at h ⊢
  refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := inducedEquivPi M hs)
    (e₂ := inducedEquivPi M' hs) (e₃ := inducedEquivPi M'' hs)
    (g₁₂ := LinearMap.piMap fun _ ↦ u.toLinearMap) (g₂₃ := LinearMap.piMap fun _ ↦ v.toLinearMap)
    (LinearMap.ext fun F ↦ funext fun i ↦ (inducedEquivPi_inducedMap hs u F i).symm)
    (LinearMap.ext fun F ↦ funext fun i ↦ (inducedEquivPi_inducedMap hs v F i).symm)).mp
      (LinearMap.exact_piMap_iff.mpr fun _ ↦ h)

section Single

variable {i : ι} (hi : s i = 1)

variable (M) in
/-- **The inclusion `M → Ind M`.** Let `s i` be the identity. Then `m` is mapped to the induced
function with value `m` at `s i` and value `0` at the other points `s j`. This is a morphism of
representations of `H`, and a section of the evaluation `Ind M → M` at the identity. It is
`TauCeti.Comodule.inducedSection` for the extension by zero of functions from `H` to `G`, so the
lemmas on `inducedSection` apply, such as `inducedEval_inducedSection` and naturality
`inducedMap_inducedSection`. -/
noncomputable abbrev inducedSingle :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    Hom R D M (induced f.toCoalgHom M) :=
  inducedSection (hs.rTensor_comp_comul_comp_extendByZero i)
    (hs.lTensor_comp_comul_comp_extendByZero hi) (hs.counit_comp_extendByZero hi)

/-- The function `inducedSingle M hs hi m` has the value `m` at `s i` and the value `0` at the other
points `s j`. -/
theorem inducedSingle_apply [DecidableEq ι] (m : M) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    inducedSingle M hs hi m = (inducedEquivPi M hs).symm (Pi.single i m) := by
  refine Subtype.ext <| hs.tensor_ext fun j ↦ ?_
  rw [coe_inducedSection_apply, ← LinearMap.lTensor_comp_apply,
    hs.restrictMulRight_comp_extendByZero, lTensor_restrictMulRight_inducedEquivPi_symm,
    Pi.single_apply]
  split_ifs <;> simp

/-- The values of `inducedSingle M hs hi m` at the points `s j`. -/
-- This takes precedence over `inducedEquivPi_apply`, which unfolds the values.
@[simp high]
theorem inducedEquivPi_inducedSingle [DecidableEq ι] (m : M) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    inducedEquivPi M hs (inducedSingle M hs hi m) = Pi.single i m := by
  rw [inducedSingle_apply, LinearEquiv.apply_symm_apply]

/-- The inclusion `inducedSingle` followed by the evaluation at the point `s j`. -/
-- This takes precedence over `inducedEval_apply`, which unfolds the evaluation.
@[simp high]
theorem inducedEval_basePointsRepresentation_inducedSingle [DecidableEq ι] (j : ι) (m : M) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    inducedEval f.toCoalgHom
        (basePointsRepresentation (H := C) _ (s j) (inducedSingle M hs hi m)) =
      if j = i then m else 0 := by
  let := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  rw [← inducedEquivPi_eq_inducedEval hs, inducedEquivPi_inducedSingle, Pi.single_apply]

end Single

variable {X : Type*} [AddCommMonoid X] [Module R X]

/-- An element of `Ind M ⊗ X` lies in the image of `Ind M ⊗ X'`, for a linear map `p : X' → X`, if
and only if its values in `M ⊗ X` at all `s i` lie in the image of `M ⊗ X'`. -/
theorem mem_range_lTensor_induced_iff {X' : Type*} [AddCommMonoid X'] [Module R X']
    (p : X' →ₗ[R] X) {t : induced f.toCoalgHom M ⊗[R] X} :
    t ∈ LinearMap.range (p.lTensor (induced f.toCoalgHom M)) ↔
      ∀ i, (LinearMap.proj i ∘ₗ (inducedEquivPi M hs).toLinearMap).rTensor X t ∈
        LinearMap.range (p.lTensor M) := by
  rw [LinearMap.lTensor_def, LinearMap.lTensor_def]
  exact TensorProduct.mem_range_map_iff_forall_rTensor_proj (inducedEquivPi M hs)
    (inducedEquivPi M hs) (fun _ _ ↦ by rw [LinearMap.id_apply, LinearMap.id_apply]) p

variable (M) in
include hs in
/-- Induction from a subgroup of finite index preserves free modules. -/
theorem free_induced [Module.Free R M] : Module.Free R (induced f.toCoalgHom M) :=
  .of_equiv (inducedEquivPi M hs).symm

variable (M) in
include hs in
/-- **The rank of an induced module.** Induction from a subgroup of finite index multiplies the rank
of a free module by the index. -/
theorem finrank_induced [StrongRankCondition R] [Module.Free R M] :
    Module.finrank R (induced f.toCoalgHom M) = Nat.card ι * Module.finrank R M := by
  rw [(inducedEquivPi M hs).finrank_eq, Module.finrank_fun_eq_nat_card_mul]

end Transversal

section Eval

variable {R C D M ι : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
variable [HopfAlgebra R D] [AddCommMonoid M] [Module R M] [Finite ι] [Comodule R D M]
variable [Module.Flat R C]
variable {f : C →ₐc[R] D} {s : ι → WithConv (C →ₐ[R] R)} (hs : f.IsRightTransversal s)

variable (M) in
include hs in
/-- **Evaluation at the identity is surjective** on a module induced from a subgroup of finite
index. So every representation of the subgroup is a quotient of the restriction of a representation
of the group. -/
theorem inducedEval_surjective :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    Function.Surjective (inducedEval (M := M) f.toCoalgHom) := fun m ↦ by
  -- `j d` is the function `n * s i ↦ d n` on `G`, and `h` is the point `d ↦ (j d)(1)` of `H`. The
  -- induced function with the value `v = h⁻¹ • m` at each `s i` is the image under `j` of
  -- `n ↦ n • v`, so its value at the identity is `h • v = m`.
  let j : D →ₐ[R] C := hs.algEquiv.symm.toAlgHom.comp (Pi.constAlgHom R ι D)
  let h : WithConv (D →ₐ[R] R) := toConv ((Bialgebra.counitAlgHom R C).comp j)
  let v : M := TensorProduct.lid R M (endOfPoint M h⁻¹.ofConv (1 ⊗ₜ m))
  have hv : (1 : R) ⊗ₜ[R] v = endOfPoint M h⁻¹.ofConv (1 ⊗ₜ m) := by
    rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
  have hF : ((inducedEquivPi M hs).symm fun _ ↦ v : M ⊗[R] C) =
      j.toLinearMap.lTensor M (coact v) := hs.tensor_ext fun i ↦ by
    have hj : (f.restrictMulRight (s i)).toLinearMap ∘ₗ j.toLinearMap = LinearMap.id :=
      LinearMap.ext fun d ↦ hs.restrictMulRight_algEquiv_symm _ i
    rw [lTensor_restrictMulRight_inducedEquivPi_symm, ← LinearMap.lTensor_comp_apply, hj,
      LinearMap.lTensor_id_apply]
  have heval (t : M ⊗[R] D) : (1 : R) ⊗ₜ[R] cofreeCounit R C M (j.toLinearMap.lTensor M t) =
      pointCochain M h.ofConv t := by
    induction t with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul m d => simp [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  refine ⟨(inducedEquivPi M hs).symm fun _ ↦ v, (TensorProduct.lid R M).symm.injective ?_⟩
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, inducedEval_apply, hF]
  calc (1 : R) ⊗ₜ[R] cofreeCounit R C M (j.toLinearMap.lTensor M (coact v))
      = pointCochain M h.ofConv (coact v) := heval _
    _ = endOfPoint M h.ofConv (1 ⊗ₜ v) := (endOfPoint_one_tmul _ _).symm
    _ = endOfPoint M h.ofConv (endOfPoint M h⁻¹.ofConv (1 ⊗ₜ m)) := by rw [hv]
    _ = 1 ⊗ₜ m := LinearMap.congr_fun (endOfPoint_comp_inv M h) _

end Eval

section Corestrict

variable {R C D E M ι : Type*} [CommRing R] [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable [Semiring D] [Bialgebra R D] [CommSemiring E] [Bialgebra R E] [AddCommMonoid M]
variable [Module R M] [Comodule R D M] {f : C →ₐc[R] D}

variable [Fintype ι] [DecidableEq ι] {s : ι → WithConv (C →ₐ[R] R)}

variable (M) in
/-- **Restriction of an induced module.** Let `G` be the disjoint union of the cosets `H s i`, and
`N → G` a homomorphism, dual to `g`, with `s i n = θ i (n) s i` for homomorphisms `θ i : N → H`. The
restriction to `N` of the module induced from `M` maps to the direct sum of the restrictions of `M`
along the `θ i`, by evaluation at the `s i`. This is an isomorphism, by
`TauCeti.Comodule.inducedPiHom_bijective`. -/
noncomputable def inducedPiHom (g : C →ₐc[R] E) (θ : ι → D →ₐc[R] E)
    (h : ∀ i, AlgHom.mapValue (Algebra.ofId R E) (s i) * g.mapDomain (toConv (AlgHom.id R E)) =
      f.mapDomain (toConv (θ i : D →ₐ[R] E)) * AlgHom.mapValue (Algebra.ofId R E) (s i)) :
    letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
    letI := pi (fun _ : ι ↦ M) fun i ↦ Corestrict (M := M) (θ i).toCoalgHom
    Hom R E (induced f.toCoalgHom M) (ι → M) :=
  letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
  piLift (fun _ : ι ↦ M) (fun i ↦ Corestrict (M := M) (θ i).toCoalgHom) fun i ↦
    inducedEvalAt M (s i) g (θ i) (h i)

/-- The components of `inducedPiHom` are the values at the coset representatives. -/
@[simp]
theorem inducedPiHom_apply (g : C →ₐc[R] E) (θ : ι → D →ₐc[R] E)
    (h : ∀ i, AlgHom.mapValue (Algebra.ofId R E) (s i) * g.mapDomain (toConv (AlgHom.id R E)) =
      f.mapDomain (toConv (θ i : D →ₐ[R] E)) * AlgHom.mapValue (Algebra.ofId R E) (s i))
    (F : induced f.toCoalgHom M) (i : ι) :
    letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
    letI := pi (fun _ : ι ↦ M) fun i ↦ Corestrict (M := M) (θ i).toCoalgHom
    inducedPiHom M g θ h F i = TensorProduct.lid R M (pointCochain M (s i).ofConv F) :=
  letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
  (piLift_apply _ _ _ F i).trans (inducedEvalAt_apply (s i) g (θ i) (h i) F)

/-- The restriction of the induced module is the direct sum of the restrictions of `M` along the
homomorphisms `θ i`. -/
theorem inducedPiHom_bijective {C D : Type*} [CommSemiring C] [HopfAlgebra R C] [Module.Flat R C]
    [CommSemiring D] [Bialgebra R D] [Comodule R D M] {f : C →ₐc[R] D}
    {s : ι → WithConv (C →ₐ[R] R)} (hs : f.IsRightTransversal s) (g : C →ₐc[R] E)
    (θ : ι → D →ₐc[R] E)
    (h : ∀ i, AlgHom.mapValue (Algebra.ofId R E) (s i) * g.mapDomain (toConv (AlgHom.id R E)) =
      f.mapDomain (toConv (θ i : D →ₐ[R] E)) * AlgHom.mapValue (Algebra.ofId R E) (s i)) :
    letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
    letI := pi (fun _ : ι ↦ M) fun i ↦ Corestrict (M := M) (θ i).toCoalgHom
    Function.Bijective (inducedPiHom M g θ h) := by
  convert (inducedEquivPi M hs).bijective using 1
  ext F i
  rw [inducedPiHom_apply, inducedEquivPi_apply]

end Corestrict

section Coind

variable {R C D M A ι : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
variable [Bialgebra R D] [AddCommMonoid M] [Module R M] [Finite ι] [Comodule R D M]
variable [Module.Flat R C] [CommRing A] [Algebra R A]
variable {f : C →ₐc[R] D} {s : ι → WithConv (C →ₐ[R] R)} (hs : f.IsRightTransversal s)

include hs in
/-- If `G` is the disjoint union of the cosets `H s i` and the spectrum of `A` is connected, then
the points of the induced module are all functions that are covariant under `H(A)`. -/
theorem inducedPointsHom_bijective [ConnectedSpace (PrimeSpectrum A)] :
    Function.Bijective (inducedPointsHom M A f) := by
  classical
  have := Fintype.ofFinite ι
  let e : A ⊗[R] induced f.toCoalgHom M ≃ₗ[A] (ι → A ⊗[R] M) :=
    ((inducedEquivPi M hs).baseChange R A _ _).trans (TensorProduct.piRight R A A fun _ ↦ M)
  have he (x) (i : ι) : e x i =
      (inducedPointsHom M A f x).val (AlgHom.mapValue (Algebra.ofId R A) (s i)) := by
    rw [inducedPointsHom_apply_mapValue_ofId]
    induction x with
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul a F => simp [e]
  refine ⟨fun x y hxy ↦ e.injective (funext fun i ↦ by rw [he, he, hxy]), fun φ ↦ ?_⟩
  refine ⟨e.symm fun i ↦ φ.val (AlgHom.mapValue (Algebra.ofId R A) (s i)), Subtype.ext ?_⟩
  funext g
  obtain ⟨h, i, rfl⟩ := hs.exists_mul_eq g
  rw [(inducedPointsHom M A f _).property, φ.property, ← he, LinearEquiv.apply_symm_apply]

variable (M A) in
/-- **Induction from a subgroup of finite index on points.** If `G` is the disjoint union of the
cosets `H s i` and the spectrum of `A` is connected, then the representation of `G(A)` on
`A ⊗ Ind M` is coinduced from the representation of `H(A)` on `A ⊗ M`. -/
noncomputable def inducedPointsEquiv [ConnectedSpace (PrimeSpectrum A)] :
    Representation.Equiv
      (pointsRepresentation (A := A) (induced f.toCoalgHom M) : Representation A _ _)
      (Representation.coind f.mapDomain (pointsRepresentation (A := A) M)) :=
  (inducedPointsHom M A f).ofBijective (inducedPointsHom_bijective hs)

/-- The isomorphism `inducedPointsEquiv` is `inducedPointsHom`. -/
@[simp]
theorem inducedPointsEquiv_apply [ConnectedSpace (PrimeSpectrum A)]
    (x : A ⊗[R] induced f.toCoalgHom M) :
    inducedPointsEquiv M A hs x = inducedPointsHom M A f x :=
  (rfl)

/-- The inverse of `inducedPointsEquiv` is a right inverse of `inducedPointsHom`. -/
@[simp]
theorem inducedPointsHom_inducedPointsEquiv_symm [ConnectedSpace (PrimeSpectrum A)]
    (F : Representation.coindV f.mapDomain (pointsRepresentation (A := A) M)) :
    inducedPointsHom M A f ((inducedPointsEquiv M A hs).symm F) = F := by
  rw [← inducedPointsEquiv_apply hs, Representation.Equiv.apply_symm_apply]

end Coind

section CoindComp

variable {R C D M A ι : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
variable [HopfAlgebra R D] [AddCommMonoid M] [Module R M] [Finite ι] [Comodule R D M]
variable [Module.Flat R C] [CommRing A] [Algebra R A] [ConnectedSpace (PrimeSpectrum A)]
variable {f : C →ₐc[R] D} {s : ι → WithConv (C →ₐ[R] R)} (hs : f.IsRightTransversal s)
variable {W W' : Type*} [Group W] [Group W'] {φ : W →* WithConv (C →ₐ[R] A)}
variable {φ' : W' →* WithConv (D →ₐ[R] A)} {ψ : W' →* W} (hcomm : f.mapDomain.comp φ' = φ.comp ψ)
variable {τ : Representation A W' (A ⊗[R] M)} (hτ : ∀ w, τ w = pointsRepresentation M (φ' w))
variable (hφ : ∀ g, ∃ h w, f.mapDomain h * φ w = g)
variable (hψ : ∀ w h, φ w = f.mapDomain h → ∃ w', ψ w' = w ∧ φ' w' = h)

/-- **Induction from a subgroup of finite index along a homomorphism.** Let the points `s i` be a
right transversal of `H` in `G`, and let the spectrum of `A` be connected. Let `φ : W → G(A)` and
`φ' : W' → H(A)` be homomorphisms that agree along `ψ : W' → W`, let `G(A) = H(A) φ(W)`, and let
`W'` map onto the fibre product of `W` and `H(A)` over `G(A)`. Then the composite with `φ` of the
representation induced from `M` is the coinduction along `ψ` (`Representation.coind`) of the
representation `τ` of `W'` on `A ⊗ M` that acts through `φ'`. -/
noncomputable def inducedPointsCompEquiv :
    Representation.Equiv
      ((pointsRepresentation (A := A) (induced f.toCoalgHom M) : Representation A _ _).comp φ)
      (Representation.coind ψ τ) :=
  ((inducedPointsEquiv M A hs).res φ).trans (Representation.coindPrecompEquiv hcomm hτ hφ hψ)

/-- `inducedPointsCompEquiv` composes a function on `G(A)` with `φ`. -/
@[simp]
theorem inducedPointsCompEquiv_apply (x : A ⊗[R] induced f.toCoalgHom M) (w : W) :
    (inducedPointsCompEquiv hs hcomm hτ hφ hψ x).val w = (inducedPointsHom M A f x).val (φ w) := by
  rw [inducedPointsCompEquiv, Representation.Equiv.trans_apply,
    Representation.coindPrecompEquiv_apply, Representation.Equiv.res_apply,
    inducedPointsEquiv_apply]

/-- The inverse of `inducedPointsCompEquiv` sends `F` to an element whose function on `G(A)` has the
value `F w` at `φ w`. -/
@[simp]
theorem inducedPointsHom_inducedPointsCompEquiv_symm_apply
    (F : Representation.coindV ψ τ) (w : W) :
    (inducedPointsHom M A f ((inducedPointsCompEquiv hs hcomm hτ hφ hψ).symm F)).val (φ w) =
      F.val w := by
  rw [← inducedPointsCompEquiv_apply hs hcomm hτ hφ hψ, Representation.Equiv.apply_symm_apply]

end CoindComp

end Comodule

end TauCeti
