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
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.RepresentationTheory.Coinduced.Precomp
public import TauCeti.RepresentationTheory.Intertwining

import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Cotensor induction from a subgroup of finite index

Let `H → G` be a homomorphism of affine group schemes over a commutative ring `R`, dual to
`f : C → D`, and let the `R`-points `s i` of `G`, for `i` in a finite set `ι`, be a right
transversal of `H` (`BialgHom.IsRightTransversal`): `G` is the disjoint union of the cosets `H s i`.
This file describes the representation `TauCeti.Comodule.induced f M` of `G` induced from a
representation `M` of `H`. Its elements are the `M`-valued functions `F` on `G` with
`F(h g) = h • F(g)`, so they are determined by the values `F(s i)`, which are arbitrary.

* As a module, `Ind M` is the direct sum of copies of `M` indexed by `ι`. In particular its rank is
  `|ι|` times the rank of `M`.
* Let `N → G` be a homomorphism such that `s i n = θ i (n) s i` for homomorphisms `θ i : N → H`, for
  example the inclusion of a normal subgroup of `G` that is contained in `H`. Then the restriction
  of `Ind M` to `N` is the direct sum of the restrictions of `M` along the `θ i`.
* Let `A` be an `R`-algebra with connected spectrum, for example an integral domain. The
  representation of the abstract group `G(A)` on `A ⊗ Ind M` is the representation coinduced from
  that of `H(A)` on `A ⊗ M`. For a general `A` this is false, since a point of `G` in `A` can lie in
  different cosets over the different components of `Spec A`.

## Main definitions

* `TauCeti.Comodule.inducedEquivPi`: the isomorphism `Ind M ≃ (ι → M)`, `F ↦ (F(s i))ᵢ`.
* `TauCeti.Comodule.inducedEvalAt`: evaluation at a point `s` of `G`, as a morphism of
  representations of `N`.
* `TauCeti.Comodule.inducedPiHom`: the morphism from the restriction of `Ind M` to `N` to the direct
  sum of the restrictions of `M` along the `θ i`.
* `TauCeti.Comodule.inducedPointsEquiv`: induction becomes coinduction on points.
* `TauCeti.Comodule.inducedPointsCompEquiv`: the same after composition with a homomorphism from a
  group `W` to `G(A)`.

## Main results

* `TauCeti.Comodule.mem_induced_iff_lTensor_restrictMulRight`: the induced functions are those
  that are `h ↦ h • F(s i)` on each coset `H s i`.
* `TauCeti.Comodule.finrank_induced`: the rank of an induced representation.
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

section Restrict

variable {R C D M : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
variable [Bialgebra R D] [AddCommMonoid M] [Module R M] [Comodule R D M] [Module.Flat R C]
variable (f : C →ₐc[R] D) (s : WithConv (C →ₐ[R] R))

/-- On the coset `H s` an induced function is `h ↦ h • F(s)`. -/
theorem lTensor_restrictMulRight_of_mem_induced {t : M ⊗[R] C} (ht : t ∈ induced f.toCoalgHom M) :
    (f.restrictMulRight s).toLinearMap.lTensor M t =
      coact (TensorProduct.lid R M (pointCochain M s.ofConv t)) := by
  apply (TensorProduct.comm R M D).injective
  rw [← pointCochain_apply, ← AlgHom.id_comp (f.restrictMulRight s),
    ← ofConv_toConv ((AlgHom.id R D).comp _), BialgHom.toConv_comp_restrictMulRight,
    pointCochain_mapDomain_convMul_of_mem_induced f ht, AlgHom.mapValue_apply, ofConv_toConv,
    pointCochain_ofId_comp, endOfPoint_one_tmul, pointCochain_apply]
  simp

end Restrict

section Transversal

variable {R C D M ι : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
variable [Bialgebra R D] [AddCommMonoid M] [Module R M] [Finite ι]
variable {f : C →ₐc[R] D} {s : ι → WithConv (C →ₐ[R] R)} (hs : f.IsRightTransversal s)

variable [Comodule R D M] [Module.Flat R C]

/-- A function on `G` that is `h ↦ h • m i` on each coset `H s i` is an induced function. -/
private theorem mem_induced_of_tensorEquiv_eq {t : M ⊗[R] C} {m : ι → M}
    (h : hs.tensorEquiv M t = fun i ↦ coact (m i)) : t ∈ induced f.toCoalgHom M := by
  refine (mem_induced_iff _).mpr ((hs.tensorEquiv (M ⊗[R] D)).injective (funext fun i ↦ ?_))
  have hi := (hs.tensorEquiv_apply t i).symm.trans (congrFun h i)
  -- Restriction to a coset commutes with left translation by `H`.
  have hf : (f.restrictMulRight (s i)).toLinearMap.lTensor D ∘ₗ
      ((f.toCoalgHom : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul) =
        Coalgebra.comul ∘ₗ (f.restrictMulRight (s i)).toLinearMap := by
    ext c
    exact (BialgHom.comul_restrictMulRight f (s i) c).symm
  rw [hs.tensorEquiv_apply, hs.tensorEquiv_apply, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hi,
    LinearMap.lTensor_tensor, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    ← LinearMap.lTensor_comp_apply, hf, LinearMap.lTensor_comp_apply, hi, coassoc_symm_apply]

include hs in
/-- **Induced functions on a disjoint union of cosets.** If `G` is the disjoint union of the cosets
`H s i`, then an `M`-valued function `F` on `G` is induced exactly when it is `h ↦ h • F(s i)` on
each of them. -/
theorem mem_induced_iff_lTensor_restrictMulRight {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔ ∀ i, (f.restrictMulRight (s i)).toLinearMap.lTensor M t =
      coact (TensorProduct.lid R M (pointCochain M (s i).ofConv t)) :=
  ⟨fun ht i ↦ lTensor_restrictMulRight_of_mem_induced f (s i) ht, fun h ↦
    mem_induced_of_tensorEquiv_eq hs (funext fun i ↦ (hs.tensorEquiv_apply t i).trans (h i))⟩

variable (M) in
/-- **Induced functions are given by their values at coset representatives.** If `G` is the disjoint
union of the cosets `H s i`, then `F ↦ (F(s i))ᵢ` is an isomorphism from `Ind M` to the families of
elements of `M`. -/
noncomputable def inducedEquivPi : induced f.toCoalgHom M ≃ₗ[R] (ι → M) where
  __ := LinearMap.pi fun i ↦ (TensorProduct.lid R M).toLinearMap ∘ₗ
    pointCochain M (s i).ofConv ∘ₗ SMulMemClass.subtype (induced f.toCoalgHom M)
  invFun m := ⟨(hs.tensorEquiv M).symm fun i ↦ coact (m i),
    mem_induced_of_tensorEquiv_eq hs (LinearEquiv.apply_symm_apply _ _)⟩
  left_inv F := Subtype.ext <| (LinearEquiv.symm_apply_eq _).mpr <| funext fun i ↦ by
    rw [hs.tensorEquiv_apply, lTensor_restrictMulRight_of_mem_induced f (s i) F.property]
    -- The right side is `coact` of the component at `i` of the linear map defined above.
    rfl
  right_inv m := funext fun i ↦ by
    have hm := lTensor_restrictMulRight_of_mem_induced f (s i)
      (mem_induced_of_tensorEquiv_eq hs ((hs.tensorEquiv M).apply_symm_apply fun i ↦ coact (m i)))
    rw [← hs.tensorEquiv_apply, LinearEquiv.apply_symm_apply] at hm
    exact (coact_injective hm).symm

/-- The component of `inducedEquivPi` at `i` is the value at `s i`. -/
@[simp]
theorem inducedEquivPi_apply (F : induced f.toCoalgHom M) (i : ι) :
    inducedEquivPi M hs F i = TensorProduct.lid R M (pointCochain M (s i).ofConv F) :=
  (rfl)

/-- The induced function with the values `m i` is `h ↦ h • m i` on the coset `H s i`. -/
theorem lTensor_restrictMulRight_inducedEquivPi_symm (m : ι → M) (i : ι) :
    (f.restrictMulRight (s i)).toLinearMap.lTensor M ((inducedEquivPi M hs).symm m : M ⊗[R] C) =
      coact (m i) := by
  rw [lTensor_restrictMulRight_of_mem_induced f (s i) (SetLike.coe_mem _),
    ← inducedEquivPi_apply hs, LinearEquiv.apply_symm_apply]

/-- The description of induced functions by their values is natural in the comodule `M`. -/
theorem inducedEquivPi_inducedMap {M' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R D M']
    (u : Hom R D M M') (F : induced f.toCoalgHom M) (i : ι) :
    inducedEquivPi M' hs (inducedMap f.toCoalgHom u F) i = u (inducedEquivPi M hs F i) := by
  rw [inducedEquivPi_apply, inducedEquivPi_apply, coe_inducedMap_apply, pointCochain_rTensor]
  induction pointCochain M (s i).ofConv (F : M ⊗[R] C) with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r m => simp

variable (M) in
include hs in
/-- Induction from a subgroup of finite index preserves finite modules. -/
theorem finite_induced [Module.Finite R M] : Module.Finite R (induced f.toCoalgHom M) :=
  .equiv (inducedEquivPi M hs).symm

variable (M) in
include hs in
/-- Induction from a subgroup of finite index preserves free modules. -/
theorem free_induced [Module.Free R M] : Module.Free R (induced f.toCoalgHom M) :=
  .of_equiv (inducedEquivPi M hs).symm

variable (M) in
include hs in
/-- **The rank of an induced module.** Induction from a subgroup of finite index multiplies the rank
by the index. -/
theorem finrank_induced [StrongRankCondition R] [Module.Free R M] [Module.Finite R M] :
    Module.finrank R (induced f.toCoalgHom M) = Nat.card ι * Module.finrank R M := by
  have := Fintype.ofFinite ι
  rw [(inducedEquivPi M hs).finrank_eq, Module.finrank_pi_fintype]
  simp

end Transversal

section Corestrict

variable {R C D E M ι : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
variable [Bialgebra R D] [CommSemiring E] [Bialgebra R E] [AddCommMonoid M] [Module R M]
variable [Comodule R D M] [Module.Flat R C] {f : C →ₐc[R] D}

variable (M) in
/-- **Evaluation at a point that intertwines two subgroups.** Let `N → G` be a homomorphism dual to
`g`, and `s` a point of `G` with `s n = θ(n) s` for a homomorphism `θ : N → H`. Evaluation at `s` is
a morphism of representations of `N` from the restriction of the induced module to `M`, on which `N`
acts through `θ`. -/
noncomputable def inducedEvalAt (s : WithConv (C →ₐ[R] R)) (g : C →ₐc[R] E) (θ : D →ₐc[R] E)
    (h : AlgHom.mapValue (Algebra.ofId R E) s * g.mapDomain (toConv (AlgHom.id R E)) =
      f.mapDomain (toConv (θ : D →ₐ[R] E)) * AlgHom.mapValue (Algebra.ofId R E) s) :
    letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
    letI := Corestrict (M := M) θ.toCoalgHom
    Hom R E (induced f.toCoalgHom M) M :=
  letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
  letI := Corestrict (M := M) θ.toCoalgHom
  { toLinearMap := (TensorProduct.lid R M).toLinearMap ∘ₗ pointCochain M s.ofConv ∘ₗ
      SMulMemClass.subtype (induced f.toCoalgHom M)
    map_coact := LinearMap.ext fun F ↦ by
      -- Both sides are values at the point `s n`, for the universal point `n` of `N`.
      have key := LinearMap.congr_fun ((Subcomodule.subtype
        (induced f.toCoalgHom M)).liftBaseChange_pointCochain_comp_endOfPoint
          (AlgHom.mapValue (Algebra.ofId R E) s) (g.mapDomain (toConv (AlgHom.id R E)))) (1 ⊗ₜ F)
      have hev : (pointCochain M (AlgHom.mapValue (Algebra.ofId R E) s).ofConv ∘ₗ
          SMulMemClass.subtype (induced f.toCoalgHom M)).liftBaseChange E =
          ((TensorProduct.lid R M).toLinearMap ∘ₗ pointCochain M s.ofConv ∘ₗ
            SMulMemClass.subtype (induced f.toCoalgHom M)).baseChange E := by
        refine TensorProduct.AlgebraTensorModule.ext fun a F ↦ ?_
        simp [AlgHom.mapValue_apply, pointCochain_ofId_comp, TensorProduct.smul_tmul']
      rw [h, LinearMap.liftBaseChange_tmul, one_smul, Subcomodule.subtype_toLinearMap, hev,
        LinearMap.comp_apply, LinearMap.comp_apply, SMulMemClass.subtype_apply,
        pointCochain_mapDomain_convMul_of_mem_induced f F.property, AlgHom.mapValue_apply,
        ofConv_toConv, pointCochain_ofId_comp, endOfPoint_one_tmul, endOfPoint_one_tmul,
        ← pointCochain_rTensor, pointCochain_apply, pointCochain_apply] at key
      have key' := (TensorProduct.comm R M E).injective key
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
        LinearMap.comp_apply, BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv,
        AlgHom.id_comp] at key'
      exact key' }

/-- Evaluation at `s` sends an induced function to its value at `s`. -/
@[simp]
theorem inducedEvalAt_apply (s : WithConv (C →ₐ[R] R)) (g : C →ₐc[R] E) (θ : D →ₐc[R] E)
    (h : AlgHom.mapValue (Algebra.ofId R E) s * g.mapDomain (toConv (AlgHom.id R E)) =
      f.mapDomain (toConv (θ : D →ₐ[R] E)) * AlgHom.mapValue (Algebra.ofId R E) s)
    (F : induced f.toCoalgHom M) :
    letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
    letI := Corestrict (M := M) θ.toCoalgHom
    inducedEvalAt M s g θ h F = TensorProduct.lid R M (pointCochain M s.ofConv F) :=
  (rfl)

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
  piLift_apply _ _ _ F i

/-- The restriction of the induced module is the direct sum of the restrictions of `M` along the
homomorphisms `θ i`. -/
theorem inducedPiHom_bijective (hs : f.IsRightTransversal s) (g : C →ₐc[R] E)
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

/-- At a coset representative, the function attached to a point of the induced module is the base
change of the evaluation. -/
private theorem inducedPointsHom_apply_rep (x : A ⊗[R] induced f.toCoalgHom M) (i : ι) :
    (inducedPointsHom M A f x).val (AlgHom.mapValue (Algebra.ofId R A) (s i)) =
      (LinearMap.proj i ∘ₗ (inducedEquivPi M hs).toLinearMap).baseChange A x := by
  induction x with
  | add x y hx hy => simp only [map_add, Submodule.coe_add, Pi.add_apply, hx, hy]
  | tmul a F =>
    rw [inducedPointsHom_tmul_apply, AlgHom.mapValue_apply, ofConv_toConv, pointCochain_ofId_comp]
    simp [TensorProduct.smul_tmul']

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
    rw [inducedPointsHom_apply_rep hs]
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
  .mk (.ofBijective (inducedPointsHom M A f).toLinearMap (inducedPointsHom_bijective hs))
    (inducedPointsHom M A f).isIntertwining'

/-- The isomorphism `inducedPointsEquiv` is `inducedPointsHom`. -/
@[simp]
theorem inducedPointsEquiv_apply [ConnectedSpace (PrimeSpectrum A)]
    (x : A ⊗[R] induced f.toCoalgHom M) :
    inducedPointsEquiv M A hs x = inducedPointsHom M A f x :=
  (rfl)

/-- **Induction from a subgroup of finite index along a homomorphism.** Let `φ : W → G(A)` and
`φ' : W' → H(A)` be homomorphisms that agree along `ψ : W' → W`, let `G(A) = H(A) φ(W)`, and let
`W'` map onto the fibre product of `W` and `H(A)` over `G(A)`. Then the composite with `φ` of the
representation induced from `M` is the coinduction along `ψ` of the composite of `M` with `φ'`. -/
noncomputable def inducedPointsCompEquiv {R C D M A ι : Type*} [CommRing R] [CommSemiring C]
    [HopfAlgebra R C] [CommSemiring D] [HopfAlgebra R D] [AddCommMonoid M] [Module R M] [Finite ι]
    [Comodule R D M] [Module.Flat R C] [CommRing A] [Algebra R A]
    [ConnectedSpace (PrimeSpectrum A)] {f : C →ₐc[R] D} {s : ι → WithConv (C →ₐ[R] R)}
    (hs : f.IsRightTransversal s) {W W' : Type*} [Group W] [Group W']
    {φ : W →* WithConv (C →ₐ[R] A)} {φ' : W' →* WithConv (D →ₐ[R] A)} {ψ : W' →* W}
    (hcomm : f.mapDomain.comp φ' = φ.comp ψ) (hφ : ∀ g, ∃ h w, f.mapDomain h * φ w = g)
    (hψ : ∀ w h, φ w = f.mapDomain h → ∃ w', ψ w' = w ∧ φ' w' = h) :
    Representation.Equiv
      ((pointsRepresentation (A := A) (induced f.toCoalgHom M) : Representation A _ _).comp φ)
      (Representation.coind ψ ((pointsRepresentation (A := A) M : Representation A _ _).comp φ')) :=
  ((inducedPointsEquiv M A hs).res φ).trans
    (Representation.coindPrecompEquiv hcomm (fun _ ↦ rfl) hφ hψ)

end Coind

end Comodule

end TauCeti
