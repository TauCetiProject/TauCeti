/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Points
public import TauCeti.Algebra.Coalgebra.Comodule.LeftRegular
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Induced comodules as functions under left translation

Let `f : H →ₗc[R] D` be a morphism of coalgebras over a commutative ring `R`, with `H` a
commutative Hopf algebra, flat over `R`, and let `M` be a right `D`-comodule. The induced
comodule `TauCeti.Comodule.induced f M ⊆ M ⊗[R] H` consists, for an affine group `G = Spec H`
and a homomorphism `B → G` with comorphism `f`, of the `M`-valued functions `F` on `G` with
`F(b g) = b • F(g)`, and `G` acts on them by right translation, `(a • F)(g) = F(g a)`
(`TauCeti.Algebra.Coalgebra.Comodule.Induced.Points`). Inverting the argument,
`F'(g) = F(g⁻¹)`, gives the description usually used for the induced modules of a reductive
group:

```text
F'(g b) = b⁻¹ • F'(g),        (a • F')(g) = F'(a⁻¹ g).
```

This file makes that description a comodule. The tensor product `M ⊗[R] H`, with `H` coacting on
the second factor by the left regular coaction `f ↦ ∑ f₍₂₎ ⊗ S(f₍₁₎)`, is a right `H`-comodule
(`TauCeti.Comodule.leftCofree`): the module of `M`-valued functions under left translation by
the inverse. The functions `F'` form its subcomodule `TauCeti.Comodule.leftInduced f M`, and
`F ↦ F' = (id ⊗ S) F` is an isomorphism of comodules from `Ind_f M` onto it
(`TauCeti.Comodule.inducedInversion`, with inverse `TauCeti.Comodule.leftInducedInversion`).
The antipode is an involution because `H` is commutative.

The inversion preserves evaluation at the identity, the counit of `H`, so it carries Frobenius
reciprocity `TauCeti.Comodule.inducedEquiv` to a reciprocity for the functions `F'`
(`TauCeti.Comodule.leftInducedEquiv`). Its inverse sends a morphism `u : N → M` of
`D`-comodules to the family of functions `g ↦ u(g⁻¹ • n)`, the tensor `(u ⊗ S) (ρ n)`.

When `f` is a morphism of commutative Hopf algebras, membership in `leftInduced f M` is the
equation `F'(g b) = b⁻¹ • F'(g)` on points with values in every commutative algebra
(`TauCeti.Comodule.mem_leftInduced_iff_forall_pointCochain`), or, without points, the equation
`∑ m ⊗ c₁ ⊗ f c₂ = ∑ m₀ ⊗ c ⊗ S m₁` for `F' = ∑ m ⊗ c`
(`TauCeti.Comodule.mem_leftInduced_iff`). Neither `f` nor the codomain coalgebra needs to be
surjective, and no flatness or finiteness is imposed on `M`.

## Main declarations

* `TauCeti.Comodule.leftCofree`: the comodule `M ⊗[R] H` under left translation by the inverse,
  with coaction `m ⊗ f ↦ ∑ (m ⊗ f₍₂₎) ⊗ S f₍₁₎` (`TauCeti.Comodule.leftCofree_coact_tmul`); on
  points, `(a • F)(g) = F(a⁻¹ g)`
  (`TauCeti.Comodule.liftBaseChange_pointCochain_comp_endOfPoint_leftCofree`).
* `TauCeti.Comodule.leftCofreeCoact_lTensor_antipode` and
  `TauCeti.Comodule.cofreeCoact_lTensor_antipode`: for commutative `H`, the antipode on the second
  factor exchanges the cofree coaction and the left translation coaction.
* `TauCeti.Comodule.leftInduced`: the functions `F'` with `F'(g b) = b⁻¹ • F'(g)`, a subcomodule
  of `leftCofree`; `TauCeti.Comodule.mem_leftInduced_iff_lTensor_antipode_mem` says that `F'`
  lies in it exactly when `(id ⊗ S) F'` lies in `Ind_f M`.
* `TauCeti.Comodule.inducedInversion` and `TauCeti.Comodule.leftInducedInversion`: the mutually
  inverse comodule isomorphisms `F ↦ (id ⊗ S) F` between `Ind_f M` and `leftInduced f M`.
* `TauCeti.Comodule.leftInducedEval`: evaluation at the identity on `leftInduced f M`, a morphism
  of `D`-comodules; `TauCeti.Comodule.leftInducedEval_inducedInversion` says that the inversion
  carries `TauCeti.Comodule.inducedEval` to it.
* `TauCeti.Comodule.leftInducedEquiv`: Frobenius reciprocity for `leftInduced f M`, with
  `TauCeti.Comodule.leftInducedEquiv_apply`, `TauCeti.Comodule.coe_leftInducedEquiv_symm_apply`
  and its compatibility `TauCeti.Comodule.leftInducedEquiv_eq_inducedEquiv_comp` with
  `TauCeti.Comodule.inducedEquiv`.
* `TauCeti.Comodule.mem_leftInduced_iff_forall_pointCochain` and
  `TauCeti.Comodule.mem_leftInduced_iff`: the equation `F'(g b) = b⁻¹ • F'(g)` on points and on
  tensors.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3–I.3.4.
* J. S. Milne, *Algebraic Groups* (2017), Proposition 22.27, for the convention of the induced
  modules.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti.Comodule

universe u v w x y

variable {R : Type u} {H : Type v}

/-! ### The cofree comodule under left translation -/

section LeftCofree

variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {M : Type x} [AddCommMonoid M] [Module R M]

variable (R H M) in
/-- The coaction `m ⊗ f ↦ ∑ (m ⊗ f₍₂₎) ⊗ S f₍₁₎` on `M ⊗[R] H`: the left regular coaction
`TauCeti.Comodule.leftRegularCoact` on the second factor, followed by reassociation. -/
noncomputable def leftCofreeCoact : M ⊗[R] H →ₗ[R] (M ⊗[R] H) ⊗[R] H :=
  (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ (leftRegularCoact R H).lTensor M

/-- The coaction `leftCofreeCoact` on a simple tensor. -/
@[simp]
theorem leftCofreeCoact_tmul (m : M) (f : H) :
    leftCofreeCoact R H M (m ⊗ₜ f) =
      (TensorProduct.assoc R M H H).symm (m ⊗ₜ leftRegularCoact R H f) := by
  simp [leftCofreeCoact]

/-- `leftCofreeCoact` is the diagonal coaction on the tensor product of `M`, with the trivial
coaction, and `H`, with the left regular coaction. -/
private theorem leftCofreeCoact_eq_tensorCoact :
    leftCofreeCoact R H M =
      letI := trivial (R := R) (C := H) (M := M)
      letI := leftRegular R H
      tensorCoact (R := R) (C := H) (M := M) (N := H) := by
  let _ := trivial (R := R) (C := H) (M := M)
  let _ := leftRegular R H
  refine TensorProduct.ext' fun m f ↦ ?_
  rw [leftCofreeCoact_tmul, tensorCoact_tmul, trivial_coact_apply, leftRegular_coact]
  induction leftRegularCoact R H f using TensorProduct.inductionOn with
  | tmul a b => simp
  | add a b ha hb => rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, ha, hb]

variable (R H M) in
/-- **The cofree comodule under left translation.** The right `H`-comodule structure on
`M ⊗[R] H` with coaction `m ⊗ f ↦ ∑ (m ⊗ f₍₂₎) ⊗ S f₍₁₎`. Reading `M ⊗[R] H` as `M`-valued
functions on the affine group of `H`, a point `a` acts by `(a • F)(g) = F(a⁻¹ g)`
(`TauCeti.Comodule.liftBaseChange_pointCochain_comp_endOfPoint_leftCofree`), whereas the cofree
comodule `TauCeti.Comodule.cofree` is right translation `(a • F)(g) = F(g a)`. It is the tensor
product of the trivial comodule `M` with the left regular comodule `H`.

This is not a global instance: `M ⊗[R] H` already carries the cofree coaction. -/
@[implicit_reducible]
noncomputable def leftCofree : Comodule R H (M ⊗[R] H) where
  coact := leftCofreeCoact R H M
  coassoc := by
    let _ := trivial (R := R) (C := H) (M := M)
    let _ := leftRegular R H
    rw [leftCofreeCoact_eq_tensorCoact]
    exact tensorCoact_coassoc
  lTensor_counit_comp_coact := by
    let _ := trivial (R := R) (C := H) (M := M)
    let _ := leftRegular R H
    rw [leftCofreeCoact_eq_tensorCoact]
    exact tensorCoact_counit

/-- The coaction of `leftCofree` is `leftCofreeCoact`. -/
@[simp]
theorem leftCofree_coact :
    letI := leftCofree R H M
    coact (R := R) (C := H) (M := M ⊗[R] H) = leftCofreeCoact R H M := (rfl)

/-- The coaction of `leftCofree` on a simple tensor: `m ⊗ f ↦ ∑ (m ⊗ f₍₂₎) ⊗ S f₍₁₎`. -/
theorem leftCofree_coact_tmul (m : M) (f : H) :
    letI := leftCofree R H M
    coact (R := R) (C := H) (M := M ⊗[R] H) (m ⊗ₜ f) =
      (TensorProduct.assoc R M H H).symm (m ⊗ₜ leftRegularCoact R H f) :=
  leftCofreeCoact_tmul m f

/-- Applying the antipode to the second factor does not change the counit projection: the
value of `F'(g) = F(g⁻¹)` at the identity is the value of `F` there. -/
@[simp]
theorem cofreeCounit_lTensor_antipode (t : M ⊗[R] H) :
    cofreeCounit R H M ((HopfAlgebra.antipode R (A := H)).lTensor M t) = cofreeCounit R H M t := by
  induction t using TensorProduct.inductionOn with
  | tmul m f => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

/-- **Left translation.** A point `a` acts on the comodule `leftCofree R H M` of `M`-valued
functions by left translation by its inverse: evaluating at a point `g` after acting by `a` is
evaluating at the product `a⁻¹ * g`. -/
theorem liftBaseChange_pointCochain_comp_endOfPoint_leftCofree {A : Type*} [CommSemiring A]
    [Algebra R A] (g a : WithConv (H →ₐ[R] A)) :
    letI := leftCofree R H M
    (pointCochain M g.ofConv).liftBaseChange A ∘ₗ endOfPoint (M ⊗[R] H) a.ofConv =
      (pointCochain M (a⁻¹ * g).ofConv).liftBaseChange A := by
  let _ := leftCofree R H M
  refine TensorProduct.AlgebraTensorModule.ext fun r F ↦ ?_
  rw [LinearMap.comp_apply, endOfPoint_tmul, map_smul, LinearMap.liftBaseChange_tmul,
    pointCochain_convMul]
  congr 1
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul m c =>
    rw [leftCofree_coact_tmul, LinearMap.lTensor_tmul, leftRegularCoact_apply]
    induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul x y => simp [TensorProduct.smul_tmul', mul_comm, WithConv.algHom_inv_def]

end LeftCofree

/-! ### The antipode exchanges the two cofree coactions -/

section Antipode

variable [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
variable {M : Type x} [AddCommMonoid M] [Module R M]

/-- Applying the antipode twice to the second factor of `M ⊗[R] H` is the identity. -/
theorem lTensor_antipode_comp_lTensor_antipode :
    (HopfAlgebra.antipode R (A := H)).lTensor M ∘ₗ (HopfAlgebra.antipode R (A := H)).lTensor M =
      LinearMap.id := by
  rw [← LinearMap.lTensor_comp]
  refine TensorProduct.ext' fun m f ↦ ?_
  simp [TauCeti.HopfAlgebra.antipode_antipode]

/-- Applying the antipode twice to the second factor of `M ⊗[R] H` is the identity. -/
@[simp]
theorem lTensor_antipode_lTensor_antipode (t : M ⊗[R] H) :
    (HopfAlgebra.antipode R (A := H)).lTensor M
        ((HopfAlgebra.antipode R (A := H)).lTensor M t) = t := by
  rw [← LinearMap.comp_apply, lTensor_antipode_comp_lTensor_antipode, LinearMap.id_apply]

/-- The antipode on the second factor turns the cofree coaction into the left translation
coaction: inversion of the argument turns right translation into left translation by the
inverse. -/
theorem leftCofreeCoact_lTensor_antipode (t : M ⊗[R] H) :
    leftCofreeCoact R H M ((HopfAlgebra.antipode R (A := H)).lTensor M t) =
      ((HopfAlgebra.antipode R (A := H)).lTensor M).rTensor H (cofreeCoact R H M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m f =>
    rw [LinearMap.lTensor_tmul, leftCofreeCoact_tmul, leftRegularCoact_antipode, cofreeCoact_tmul]
    induction Coalgebra.comul (R := R) f using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- The antipode on the second factor turns the left translation coaction into the cofree
coaction. -/
theorem cofreeCoact_lTensor_antipode (t : M ⊗[R] H) :
    cofreeCoact R H M ((HopfAlgebra.antipode R (A := H)).lTensor M t) =
      ((HopfAlgebra.antipode R (A := H)).lTensor M).rTensor H (leftCofreeCoact R H M t) := by
  conv_rhs => rw [← lTensor_antipode_lTensor_antipode t, leftCofreeCoact_lTensor_antipode,
    ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rw [lTensor_antipode_comp_lTensor_antipode, LinearMap.rTensor_id_apply]

end Antipode

/-! ### The induced comodule under left translation -/

section Induced

variable [CommRing R] [CommSemiring H] [HopfAlgebra R H] [Module.Flat R H]
variable {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable (f : H →ₗc[R] D)
variable {M : Type x} [AddCommMonoid M] [Module R M] [Comodule R D M]

attribute [local instance] cofree

/-- The ambient tensor of the coaction of an element of the induced comodule is its cofree
coaction. -/
private theorem rTensor_subtype_coact_induced (t : induced f M) :
    (SMulMemClass.subtype (induced f M)).rTensor H (coact (R := R) (C := H) t) =
      cofreeCoact R H M t := by
  rw [Subcomodule.subtype_rTensor_coact, cofree_coact, cofreeCoact_def]

variable (M) in
/-- The inversion `F ↦ (id ⊗ S) F` on the induced comodule, as a comodule morphism into the
cofree comodule under left translation. -/
private noncomputable def inducedInversionAux :
    letI := leftCofree R H M
    Hom R H (induced f M) (M ⊗[R] H) :=
  letI := leftCofree R H M
  { toLinearMap :=
      (HopfAlgebra.antipode R (A := H)).lTensor M ∘ₗ SMulMemClass.subtype (induced f M)
    map_coact := by
      refine LinearMap.ext fun t ↦ ?_
      have h := rTensor_subtype_coact_induced f t
      rw [LinearMap.comp_apply, LinearMap.comp_apply, leftCofree_coact, LinearMap.comp_apply,
        SMulMemClass.subtype_apply, leftCofreeCoact_lTensor_antipode, ← h, ← LinearMap.comp_apply
          (((HopfAlgebra.antipode R (A := H)).lTensor M).rTensor H), ← LinearMap.rTensor_comp,
        LinearMap.rTensor_def] }

variable (M) in
/-- **The induced comodule under left translation.** The subcomodule of the cofree comodule
under left translation, `TauCeti.Comodule.leftCofree`, of the functions `F' = (id ⊗ S) F` for
`F` in the induced comodule `Ind_f M`. For a morphism of commutative Hopf algebras these are the
functions with `F'(g b) = b⁻¹ • F'(g)` (`TauCeti.Comodule.mem_leftInduced_iff_forall_pointCochain`),
acted on by `(a • F')(g) = F'(a⁻¹ g)`. -/
noncomputable def leftInduced :
    letI := leftCofree R H M
    Subcomodule R H (M ⊗[R] H) :=
  letI := leftCofree R H M
  Hom.range (inducedInversionAux f M)

private theorem inducedInversionAux_apply (t : induced f M) :
    letI := leftCofree R H M
    inducedInversionAux f M t = (HopfAlgebra.antipode R (A := H)).lTensor M t :=
  (rfl)

/-- A tensor `F'` lies in `leftInduced f M` exactly when `(id ⊗ S) F'` lies in the induced
comodule. -/
theorem mem_leftInduced_iff_lTensor_antipode_mem {t : M ⊗[R] H} :
    t ∈ leftInduced f M ↔ (HopfAlgebra.antipode R (A := H)).lTensor M t ∈ induced f M := by
  let _ := leftCofree R H M
  rw [leftInduced, Hom.mem_range]
  refine ⟨?_, fun ht ↦ ⟨⟨_, ht⟩, by
    rw [inducedInversionAux_apply, lTensor_antipode_lTensor_antipode]⟩⟩
  rintro ⟨s, rfl⟩
  rw [inducedInversionAux_apply, lTensor_antipode_lTensor_antipode]
  exact s.property

/-- The inversion `F' ↦ (id ⊗ S) F'` on `leftInduced f M`, as a comodule morphism into the
cofree comodule. -/
private noncomputable def leftInducedInversionAux : Hom R H (leftInduced f M) (M ⊗[R] H) :=
  { toLinearMap :=
      (HopfAlgebra.antipode R (A := H)).lTensor M ∘ₗ SMulMemClass.subtype (leftInduced f M)
    map_coact := by
      refine LinearMap.ext fun t ↦ ?_
      have h : (SMulMemClass.subtype (leftInduced f M)).rTensor H (coact (R := R) (C := H) t) =
          leftCofreeCoact R H M t := by
        let _ := leftCofree R H M
        rw [Subcomodule.subtype_rTensor_coact, leftCofree_coact]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, cofree_coact, ← cofreeCoact_def,
        LinearMap.comp_apply, SMulMemClass.subtype_apply, cofreeCoact_lTensor_antipode, ← h,
        ← LinearMap.comp_apply (((HopfAlgebra.antipode R (A := H)).lTensor M).rTensor H),
        ← LinearMap.rTensor_comp, LinearMap.rTensor_def] }

variable (M) in
/-- **Inversion of the argument.** The comodule morphism `F ↦ F' = (id ⊗ S) F` from the induced
comodule `Ind_f M`, functions with `F(b g) = b • F(g)` under right translation, to
`leftInduced f M`, functions with `F'(g b) = b⁻¹ • F'(g)` under left translation. It is an
isomorphism, with inverse `TauCeti.Comodule.leftInducedInversion`. -/
noncomputable def inducedInversion : Hom R H (induced f M) (leftInduced f M) :=
  letI := leftCofree R H M
  (inducedInversionAux f M).codRestrict (leftInduced f M) (Hom.mem_range_self _)

/-- The inversion `inducedInversion` applies the antipode to the second factor. -/
@[simp]
theorem coe_inducedInversion_apply (t : induced f M) :
    (inducedInversion f M t : M ⊗[R] H) = (HopfAlgebra.antipode R (A := H)).lTensor M t := by
  let _ := leftCofree R H M
  exact Hom.codRestrict_apply (inducedInversionAux f M) (leftInduced f M) _ t

variable (M) in
/-- The inverse `F' ↦ (id ⊗ S) F'` of `TauCeti.Comodule.inducedInversion`, from the functions
with `F'(g b) = b⁻¹ • F'(g)` under left translation to the induced comodule. -/
noncomputable def leftInducedInversion : Hom R H (leftInduced f M) (induced f M) :=
  (leftInducedInversionAux f).codRestrict (induced f M) fun t ↦
    (mem_leftInduced_iff_lTensor_antipode_mem f).mp t.property

/-- The inversion `leftInducedInversion` applies the antipode to the second factor. -/
@[simp]
theorem coe_leftInducedInversion_apply (t : leftInduced f M) :
    (leftInducedInversion f M t : M ⊗[R] H) = (HopfAlgebra.antipode R (A := H)).lTensor M t := by
  exact Hom.codRestrict_apply (leftInducedInversionAux f) (induced f M) _ t

/-- The two inversions are inverse to each other on the induced comodule. -/
@[simp]
theorem leftInducedInversion_inducedInversion (t : induced f M) :
    leftInducedInversion f M (inducedInversion f M t) = t :=
  Subtype.ext <| by simp

/-- The two inversions are inverse to each other on `leftInduced f M`. -/
@[simp]
theorem inducedInversion_leftInducedInversion (t : leftInduced f M) :
    inducedInversion f M (leftInducedInversion f M t) = t :=
  Subtype.ext <| by simp

/-- `leftInducedInversion` composed with `inducedInversion` is the identity. -/
theorem leftInducedInversion_comp_inducedInversion :
    (leftInducedInversion f M).comp (inducedInversion f M) = Hom.id R H (induced f M) :=
  Hom.ext fun t ↦ by rw [Hom.comp_apply, leftInducedInversion_inducedInversion, Hom.id_apply]

/-- `inducedInversion` composed with `leftInducedInversion` is the identity. -/
theorem inducedInversion_comp_leftInducedInversion :
    (inducedInversion f M).comp (leftInducedInversion f M) = Hom.id R H (leftInduced f M) :=
  Hom.ext fun t ↦ by rw [Hom.comp_apply, inducedInversion_leftInducedInversion, Hom.id_apply]

/-- `inducedInversion` is bijective. -/
theorem inducedInversion_bijective : Function.Bijective (inducedInversion f M) :=
  Function.bijective_iff_has_inverse.mpr ⟨leftInducedInversion f M,
    leftInducedInversion_inducedInversion f, inducedInversion_leftInducedInversion f⟩

/-- `leftInducedInversion` is bijective. -/
theorem leftInducedInversion_bijective : Function.Bijective (leftInducedInversion f M) :=
  Function.bijective_iff_has_inverse.mpr ⟨inducedInversion f M,
    inducedInversion_leftInducedInversion f, leftInducedInversion_inducedInversion f⟩

/-! ### Evaluation at the identity and Frobenius reciprocity -/

/-- **Evaluation at the identity** on the functions with `F'(g b) = b⁻¹ • F'(g)`: the counit
projection `F' ↦ (id ⊗ ε) F'`. After corestricting `leftInduced f M` along `f` it is a morphism
of `D`-comodules, the counit of the reciprocity `TauCeti.Comodule.leftInducedEquiv`. -/
noncomputable def leftInducedEval :
    letI := Corestrict (M := leftInduced f M) f
    Hom R D (leftInduced f M) M :=
  letI := Corestrict (M := leftInduced f M) f
  letI := Corestrict (M := induced f M) f
  (inducedEval f).comp (corestrictHom f (leftInducedInversion f M))

/-- Evaluation at the identity applies the counit of `H` to the second factor. -/
@[simp]
theorem leftInducedEval_apply (t : leftInduced f M) :
    letI := Corestrict (M := leftInduced f M) f
    leftInducedEval f t = cofreeCounit R H M t := by
  let _ := Corestrict (M := leftInduced f M) f
  let _ := Corestrict (M := induced f M) f
  rw [leftInducedEval, Hom.comp_apply, corestrictHom_apply, inducedEval_apply,
    coe_leftInducedInversion_apply, cofreeCounit_lTensor_antipode]

/-- **The inversion preserves evaluation at the identity.** Evaluating `F' = (id ⊗ S) F` at the
identity is evaluating `F` there: `inducedInversion` carries the counit
`TauCeti.Comodule.inducedEval` of Frobenius reciprocity to `leftInducedEval`. -/
theorem leftInducedEval_inducedInversion (t : induced f M) :
    letI := Corestrict (M := leftInduced f M) f
    letI := Corestrict (M := induced f M) f
    leftInducedEval f (inducedInversion f M t) = inducedEval f t := by
  let _ := Corestrict (M := leftInduced f M) f
  let _ := Corestrict (M := induced f M) f
  rw [leftInducedEval_apply, coe_inducedInversion_apply, cofreeCounit_lTensor_antipode,
    inducedEval_apply]

variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R H N]

/-- Composing a morphism into `leftInduced f M` with evaluation at the identity is the forward map
of Frobenius reciprocity applied to its composite with the inversion. -/
private theorem leftInducedEval_comp_corestrictHom (φ : Hom R H N (leftInduced f M)) :
    letI := Corestrict (M := N) f
    letI := Corestrict (M := leftInduced f M) f
    (leftInducedEval f).comp (corestrictHom f φ) =
      inducedEquiv f ((leftInducedInversion f M).comp φ) := by
  let _ := Corestrict (M := N) f
  let _ := Corestrict (M := leftInduced f M) f
  let _ := Corestrict (M := induced f M) f
  refine Hom.ext fun n ↦ ?_
  rw [inducedEquiv_apply, Hom.comp_apply, Hom.comp_apply, corestrictHom_apply,
    corestrictHom_apply, leftInducedEval_apply, inducedEval_apply, Hom.comp_apply,
    coe_leftInducedInversion_apply, cofreeCounit_lTensor_antipode]

/-- **Frobenius reciprocity for the functions with `F'(g b) = b⁻¹ • F'(g)`.** Morphisms of
`H`-comodules from `N` into `leftInduced f M` are exactly morphisms of `D`-comodules from the
corestriction of `N` to `M`. The forward map composes with evaluation at the identity
(`TauCeti.Comodule.leftInducedEquiv_apply`); the inverse sends `u` to the family of functions
`g ↦ u(g⁻¹ • n)`, the tensor `(u ⊗ S) (ρ n)`
(`TauCeti.Comodule.coe_leftInducedEquiv_symm_apply`). -/
noncomputable def leftInducedEquiv :
    Hom R H N (leftInduced f M) ≃ₗ[R] (letI := Corestrict (M := N) f; Hom R D N M) :=
  letI := Corestrict (M := N) f
  letI := Corestrict (M := leftInduced f M) f
  { toFun φ := (leftInducedEval f).comp (corestrictHom f φ)
    map_add' φ ψ := Hom.ext fun n ↦ by simp
    map_smul' r φ := Hom.ext fun n ↦ by simp
    invFun u := (inducedInversion f M).comp ((inducedEquiv f).symm u)
    left_inv φ := by
      simp only
      rw [leftInducedEval_comp_corestrictHom, LinearEquiv.symm_apply_apply, ← Hom.comp_assoc,
        inducedInversion_comp_leftInducedInversion, Hom.id_comp]
    right_inv u := by
      simp only
      rw [leftInducedEval_comp_corestrictHom, ← Hom.comp_assoc,
        leftInducedInversion_comp_inducedInversion, Hom.id_comp, LinearEquiv.apply_symm_apply] }

/-- The forward map of reciprocity composes with evaluation at the identity. -/
@[simp]
theorem leftInducedEquiv_apply (φ : Hom R H N (leftInduced f M)) :
    letI := Corestrict (M := N) f
    letI := Corestrict (M := leftInduced f M) f
    leftInducedEquiv f φ = (leftInducedEval f).comp (corestrictHom f φ) :=
  (rfl)

/-- **The inversion intertwines Frobenius reciprocity.** Reciprocity for `leftInduced f M` is
reciprocity `TauCeti.Comodule.inducedEquiv` for the induced comodule, after composing with the
inversion `leftInducedInversion`. -/
theorem leftInducedEquiv_eq_inducedEquiv_comp (φ : Hom R H N (leftInduced f M)) :
    leftInducedEquiv f φ = inducedEquiv f ((leftInducedInversion f M).comp φ) :=
  leftInducedEval_comp_corestrictHom f φ

/-- The inverse of reciprocity for `leftInduced f M` is the inverse of reciprocity for the
induced comodule, followed by the inversion `inducedInversion`. -/
theorem leftInducedEquiv_symm_apply (u : letI := Corestrict (M := N) f; Hom R D N M) :
    (leftInducedEquiv f).symm u = (inducedInversion f M).comp ((inducedEquiv f).symm u) :=
  (rfl)

/-- The function attached to a morphism `u : N → M` of `D`-comodules and a vector `n` by the
inverse of reciprocity is `(u ⊗ S) (ρ n)`, the function `g ↦ u(g⁻¹ • n)`. -/
@[simp]
theorem coe_leftInducedEquiv_symm_apply (u : letI := Corestrict (M := N) f; Hom R D N M)
    (n : N) :
    letI := Corestrict (M := N) f
    ((leftInducedEquiv f).symm u n : M ⊗[R] H) =
      TensorProduct.map u.toLinearMap (HopfAlgebra.antipode R (A := H))
        (coact (R := R) (C := H) (M := N) n) := by
  rw [leftInducedEquiv_symm_apply, Hom.comp_apply, coe_inducedInversion_apply,
    inducedEquiv_symm_apply, coe_inducedLift_apply, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor]

end Induced

/-! ### The equation `F'(g b) = b⁻¹ • F'(g)` -/

section HopfMorphism

variable [CommRing R] [CommSemiring H] [HopfAlgebra R H]
variable {K : Type w} [CommSemiring K] [HopfAlgebra R K] (q : H →ₐc[R] K)
variable {M : Type x} [AddCommMonoid M] [Module R M]

/-- The linear equivalence `(m ⊗ k) ⊗ h ↦ (m ⊗ S h) ⊗ S k`, which carries the two sides of the
cotensor equalizer at `(id ⊗ S) F'` to the two sides of the equation of `leftInduced`. -/
private noncomputable def inversionEquiv : (M ⊗[R] K) ⊗[R] H ≃ₗ[R] (M ⊗[R] H) ⊗[R] K :=
  ((TauCeti.HopfAlgebra.antipodeAlgEquiv (R := R) (A := H)).toLinearEquiv.lTensor (M ⊗[R] K)).trans
    ((TensorProduct.rightComm R M K H).trans
      ((TauCeti.HopfAlgebra.antipodeAlgEquiv (R := R) (A := K)).toLinearEquiv.lTensor (M ⊗[R] H)))

private theorem inversionEquiv_tmul (m : M) (k : K) (h : H) :
    inversionEquiv ((m ⊗ₜ[R] k) ⊗ₜ[R] h) =
      (m ⊗ₜ[R] HopfAlgebra.antipode R h) ⊗ₜ[R] HopfAlgebra.antipode R k := by
  simp [inversionEquiv]

/-- `inversionEquiv` carries the comultiplication side of the cotensor equalizer at
`(id ⊗ S) t` to the comultiplication side of the equation of `leftInduced`. -/
private theorem inversionEquiv_assoc_symm_lTensor_antipode (t : M ⊗[R] H) :
    inversionEquiv ((TensorProduct.assoc R M K H).symm
        (((q.toCoalgHom : H →ₗ[R] K).rTensor H ∘ₗ Coalgebra.comul).lTensor M
          ((HopfAlgebra.antipode R (A := H)).lTensor M t))) =
      (TensorProduct.assoc R M H K).symm
        (((q : H →ₗ[R] K).lTensor H ∘ₗ Coalgebra.comul).lTensor M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m c =>
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply,
      TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
    induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
    | tmul a b =>
      simp [inversionEquiv_tmul, BialgHomClass.map_antipode, TauCeti.HopfAlgebra.antipode_antipode]
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

variable [Comodule R K M]

/-- `inversionEquiv` carries the coaction side of the cotensor equalizer at `(id ⊗ S) t` to the
coaction side of the equation of `leftInduced`. -/
private theorem inversionEquiv_rTensor_coact_lTensor_antipode (t : M ⊗[R] H) :
    inversionEquiv ((coact (R := R) (C := K) (M := M)).rTensor H
        ((HopfAlgebra.antipode R (A := H)).lTensor M t)) =
      (HopfAlgebra.antipode R (A := K)).lTensor (M ⊗[R] H)
        (TensorProduct.rightComm R M K H ((coact (R := R) (C := K) (M := M)).rTensor H t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul m c =>
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    induction coact (R := R) (C := K) (M := M) m using TensorProduct.inductionOn with
    | tmul n k => simp [inversionEquiv_tmul, TauCeti.HopfAlgebra.antipode_antipode]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

variable [Module.Flat R H]

/-- **The functions with `F'(g b) = b⁻¹ • F'(g)`, on points.** For a morphism `q` of commutative
Hopf algebras, a tensor `F'` lies in `leftInduced q M` exactly when
`F'(g b) = b⁻¹ • F'(g)` for every point `g` of `H` and every point `b` of `K` with values in
every commutative algebra, where `g b` is the product of `g` with the image of `b`. -/
theorem mem_leftInduced_iff_forall_pointCochain {t : M ⊗[R] H} :
    t ∈ leftInduced q.toCoalgHom M ↔
      ∀ (A : Type max v w y) [CommSemiring A] [Algebra R A] (b : WithConv (K →ₐ[R] A))
        (g : WithConv (H →ₐ[R] A)),
        pointCochain M (g * q.mapDomain b).ofConv t =
          endOfPoint M (b⁻¹).ofConv (pointCochain M g.ofConv t) := by
  rw [mem_leftInduced_iff_lTensor_antipode_mem,
    mem_induced_iff_forall_pointCochain_lTensor_antipode.{u, v, w, x, y}]
  simp only [lTensor_antipode_lTensor_antipode]

/-- **The functions with `F'(g b) = b⁻¹ • F'(g)`.** For a morphism `q` of commutative Hopf
algebras, a tensor `F' = ∑ m ⊗ c` lies in `leftInduced q M` exactly when
`∑ (m ⊗ c₁) ⊗ q c₂ = ∑ (m₀ ⊗ c) ⊗ S m₁` in `(M ⊗[R] H) ⊗[R] K`, where `ρ m = ∑ m₀ ⊗ m₁`. -/
theorem mem_leftInduced_iff {t : M ⊗[R] H} :
    t ∈ leftInduced q.toCoalgHom M ↔
      (TensorProduct.assoc R M H K).symm
          (((q : H →ₗ[R] K).lTensor H ∘ₗ Coalgebra.comul).lTensor M t) =
        (HopfAlgebra.antipode R (A := K)).lTensor (M ⊗[R] H)
          (TensorProduct.rightComm R M K H ((coact (R := R) (C := K) (M := M)).rTensor H t)) := by
  rw [mem_leftInduced_iff_lTensor_antipode_mem, mem_induced_iff, ← inversionEquiv.injective.eq_iff,
    inversionEquiv_rTensor_coact_lTensor_antipode, eq_comm,
    inversionEquiv_assoc_symm_lTensor_antipode]

end HopfMorphism

end TauCeti.Comodule
