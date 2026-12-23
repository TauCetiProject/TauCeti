/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic

/-!
# Averages of natural functions under an affine group

Let `H` be a commutative Hopf algebra over a commutative ring `k`, and let `G` be the affine group
with coordinate ring `H`. Let `X` be a functor on commutative `k`-algebras on which `G` acts. A
linear functional `λ` on `H` gives an average of a function `f` on `X`: at a point `x` of `X(R)`, it
is the value of `λ` on the function `g ↦ f (g⁻¹ • x)` on `G`. This function is the value of `f` at
the point `u⁻¹ • x` over `R ⊗ H`, where `u` is the universal point of `G`.

If `λ` is a left cointegral, then the average of a natural function is natural and invariant. If
also `λ 1 = 1`, then the average of an invariant function is the function itself. So over a field
the average is a projection onto the invariant natural functions when `G` is linearly reductive. The
functor `X` need not be representable, and the average commutes with the pullback along each
equivariant map.

## Main definitions

* `TauCeti.InvariantWordAlgebra.average`: the average of a function for a functional `λ`, as a
  `k`-linear map.

## Main results

* `TauCeti.InvariantWordAlgebra.average_apply`: the value of the average at a point.
* `TauCeti.InvariantWordAlgebra.average_mem_naturalInvariants`: for a left cointegral, the average
  of a natural function is a natural invariant function.
* `TauCeti.InvariantWordAlgebra.average_eq_self`: for `λ 1 = 1`, a natural invariant function is its
  own average.
* `TauCeti.InvariantWordAlgebra.average_comp`: the average commutes with the pullback along a
  natural equivariant map.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.l.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.3.
-/

public section

open CategoryTheory TensorProduct
open TauCeti.HopfAlgebra (ofConv_universalPoint_apply pointsFunctor pointsFunctor_map_eq_mapValue
  pointsFunctor_map_lift_universalPoint pointsFunctor_map_universalPoint universalPoint)

universe u a

namespace TauCeti.InvariantWordAlgebra

noncomputable section

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]

section Contraction

variable (l : Module.Dual k H)

/-- The contraction `r ⊗ h ↦ l h • r` with a linear functional `l`. -/
private def contract (R : Type a) [CommRing R] [Algebra k R] : R ⊗[k] H →ₗ[k] R :=
  (TensorProduct.rid k R).toLinearMap ∘ₗ l.lTensor R

private theorem contract_tmul {R : Type a} [CommRing R] [Algebra k R] (r : R) (h : H) :
    contract l R (r ⊗ₜ h) = l h • r := by
  simp [contract]

/-- The contraction is natural in the coefficient algebra. -/
private theorem contract_map {R S : Type a} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (y : R ⊗[k] H) :
    contract l S (Algebra.TensorProduct.map f (AlgHom.id k H) y) = f (contract l R y) := by
  induction y with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul r h => simp only [Algebra.TensorProduct.map_tmul, contract_tmul, AlgHom.id_apply, map_smul]

end Contraction

/-- The inclusion of `R` into `R ⊗ H`. -/
private def incl (H : Type a) [CommRing H] [HopfAlgebra k H] (R : CommAlgCat.{a} k) :
    R ⟶ .of k (R ⊗[k] H) :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

private theorem incl_apply (R : CommAlgCat.{a} k) (r : R) : (incl H R).hom r = r ⊗ₜ[k] (1 : H) := by
  rw [incl, CommAlgCat.hom_ofHom, Algebra.TensorProduct.includeLeft_apply]

/-- The contraction on the object `R ⊗ H` of the category of commutative algebras. -/
private def contractObj (l : Module.Dual k H) (R : CommAlgCat.{a} k) :
    CommAlgCat.of k (R ⊗[k] H) →ₗ[k] R :=
  contract l R

section Translate

variable {R : CommAlgCat.{a} k} (g : (pointsFunctor (R := k) (H := H)).obj R)

/-- The map `H → R ⊗ H` of the point `g * u`, for a point `g` over `R` and the universal point
`u`. -/
private def translatePoint : H →ₐ[k] R ⊗[k] H :=
  (Algebra.TensorProduct.map (WithConv.ofConv g) (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H)

private theorem toConv_translatePoint :
    (WithConv.toConv (translatePoint g) :
        (pointsFunctor (R := k) (H := H)).obj (.of k (R ⊗[k] H))) =
      (pointsFunctor (R := k) (H := H)).map (incl H R) g * universalPoint H R := by
  have hg : (pointsFunctor (R := k) (H := H)).map (incl H R) g =
      WithConv.toConv ((incl H R).hom.comp (WithConv.ofConv g)) :=
    (pointsFunctor_map_eq_mapValue (incl H R) g).trans (AlgHom.mapValue_apply _ _)
  have hu : universalPoint H R = WithConv.toConv Algebra.TensorProduct.includeRight :=
    WithConv.ofConv_injective (AlgHom.ext fun h ↦
      (ofConv_universalPoint_apply H R h).trans (Algebra.TensorProduct.includeRight_apply h).symm)
  have e : Algebra.TensorProduct.map (WithConv.ofConv g) (AlgHom.id k H) =
      Algebra.TensorProduct.lift ((incl H R).hom.comp (WithConv.ofConv g))
        Algebra.TensorProduct.includeRight fun _ _ ↦ .all _ _ :=
    Algebra.TensorProduct.ext' fun x h ↦ by simp [incl]
  rw [hg, hu]
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  refine Eq.trans ?_ (AlgHom.convMul_apply (WithConv.toConv ((incl H R).hom.comp
    (WithConv.ofConv g))) (WithConv.toConv Algebra.TensorProduct.includeRight) h).symm
  rw [WithConv.ofConv_toConv, translatePoint, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, e]

/-- The endomorphism of the `R`-algebra `R ⊗ H` that sends the universal point `u` to `g * u`. -/
private def translate : CommAlgCat.of k (R ⊗[k] H) ⟶ .of k (R ⊗[k] H) :=
  CommAlgCat.ofHom <| Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (translatePoint g) fun _ _ ↦ .all _ _

private theorem incl_translate : incl H R ≫ translate g = incl H R := by
  ext r
  simp [incl, translate]

private theorem map_translate_universalPoint :
    (pointsFunctor (R := k) (H := H)).map (translate g) (universalPoint H R) =
      (pointsFunctor (R := k) (H := H)).map (incl H R) g * universalPoint H R := by
  refine Eq.trans ?_ (toConv_translatePoint g)
  rw [translate]
  exact pointsFunctor_map_lift_universalPoint (A := R) (B := .of k (R ⊗[k] H))
    Algebra.TensorProduct.includeLeft (WithConv.toConv (translatePoint g))

/-- A left cointegral does not see the translation of the universal point. -/
private theorem contract_translate {l : Module.Dual k H} (hl : IsLeftCointegral l)
    (y : R ⊗[k] H) : contract l R ((translate g).hom y) = contract l R y := by
  have key (r : R) (z : H ⊗[k] H) : contract l R (r ⊗ₜ[k] (1 : H) *
      Algebra.TensorProduct.map (WithConv.ofConv g) (AlgHom.id k H) z) =
      r * WithConv.ofConv g (TensorProduct.rid k H (l.lTensor H z)) := by
    induction z with
    | add z z' hz hz' => simp only [map_add, mul_add, hz, hz']
    | tmul x h => simp [contract_tmul]
  induction y with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul r h =>
    have e : (translate g).hom (r ⊗ₜ[k] h) = r ⊗ₜ[k] (1 : H) *
        Algebra.TensorProduct.map (WithConv.ofConv g) (AlgHom.id k H) (Coalgebra.comul h) := by
      simp [translate, translatePoint]
    rw [e, key, (isLeftCointegral_def l).mp hl h, contract_tmul]
    simp

end Translate

/-- The contractions of the values of `f` at the points `F R x`, as a linear map in `f`. -/
private def contractAlong (l : Module.Dual k H) {X : CommAlgCat.{a} k → Type*}
    (F : ∀ R : CommAlgCat.{a} k, X R → X (.of k (R ⊗[k] H))) :
    (∀ R : CommAlgCat.{a} k, X R → R) →ₗ[k] ∀ R : CommAlgCat.{a} k, X R → R where
  toFun f R x := contractObj l R (f _ (F R x))
  map_add' _ _ := by ext R x; exact (contractObj l R).map_add _ _
  map_smul' r _ := by ext R x; exact (contractObj l R).map_smul r _

section Average

variable {X : CommAlgCat.{a} k → Type*}
  [∀ R, MulAction ((pointsFunctor (R := k) (H := H)).obj R) (X R)]
  (m : ∀ {R S : CommAlgCat.{a} k}, (R ⟶ S) → X R → X S)

/-- The average of a function `f` on `X` for a functional `l` on the coordinate ring `H` of a
group `G` that acts on `X`. Its value at `x` is the value of `l` on the function
`g ↦ f (g⁻¹ • x)` on `G`. The maps `m` are the changes of coefficients of `X`. -/
def average (l : Module.Dual k H) :
    (∀ R : CommAlgCat.{a} k, X R → R) →ₗ[k] ∀ R : CommAlgCat.{a} k, X R → R :=
  contractAlong l fun R x ↦ (universalPoint H R)⁻¹ • m (incl H R) x

private theorem average_eq_contract (l : Module.Dual k H) (f : ∀ R : CommAlgCat.{a} k, X R → R)
    (R : CommAlgCat.{a} k) (x : X R) : average m l f R x =
      contract l R (f (.of k (R ⊗[k] H)) ((universalPoint H R)⁻¹ • m (incl H R) x)) := by
  simp only [average, contractAlong, contractObj, LinearMap.coe_mk, AddHom.coe_mk]

/-- The value of the average at `x`: the functional `l`, applied in the second factor of `R ⊗[k] H`
to the value of `f` at the point `u⁻¹ • x`, where `u` is the universal point of `G`. -/
-- Not `@[simp]`: the average is used through its properties, and the right-hand side is larger.
theorem average_apply (l : Module.Dual k H) (f : ∀ R : CommAlgCat.{a} k, X R → R)
    (R : CommAlgCat.{a} k) (x : X R) : average m l f R x =
      TensorProduct.rid k R
        (l.lTensor R (f (.of k (R ⊗[k] H)) ((universalPoint H R)⁻¹ •
          m (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft) x))) := by
  simp only [average_eq_contract, incl, contract, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

variable {m}

/-- For a left cointegral, the average of a natural function is natural and invariant. -/
theorem average_mem_naturalInvariants {l : Module.Dual k H} (hl : IsLeftCointegral l)
    (hm : ∀ {R S T : CommAlgCat.{a} k} (b : R ⟶ S) (c : S ⟶ T) x, m c (m b x) = m (b ≫ c) x)
    (hsmul : ∀ {R S : CommAlgCat.{a} k} (b : R ⟶ S)
      (g : (pointsFunctor (R := k) (H := H)).obj R) x,
      m b (g • x) = (pointsFunctor (R := k) (H := H)).map b g • m b x)
    {f : ∀ R : CommAlgCat.{a} k, X R → R}
    (hf : ∀ {R S : CommAlgCat.{a} k} (b : R ⟶ S) x, b.hom (f R x) = f S (m b x)) :
    average m l f ∈ naturalInvariants m
      fun R (g : (pointsFunctor (R := k) (H := H)).obj R) x ↦ g • x := by
  refine mem_naturalInvariants.mpr ⟨fun {R S} b x ↦ ?_, fun R g x ↦ ?_⟩
  · let B : CommAlgCat.of k (R ⊗[k] H) ⟶ .of k (S ⊗[k] H) :=
      CommAlgCat.ofHom (Algebra.TensorProduct.map b.hom (AlgHom.id k H))
    have hB : incl H R ≫ B = b ≫ incl H S := by
      ext r
      simp [incl, B]
    rw [average_eq_contract, average_eq_contract, ← contract_map l b.hom]
    refine congrArg _ ((hf B _).trans (congrArg _ ?_))
    rw [hsmul, map_inv, pointsFunctor_map_universalPoint, hm, hm, hB]
  · rw [average_eq_contract, average_eq_contract]
    refine ((contract_translate g⁻¹ hl (f (.of k (R ⊗[k] H))
      ((universalPoint H R)⁻¹ • m (incl H R) x))).symm.trans (congrArg (contract l R)
        ((hf (translate g⁻¹) _).trans (congrArg (f _) ?_)))).symm
    rw [hsmul, map_inv, map_translate_universalPoint, hm, incl_translate, hsmul, map_inv,
      mul_inv_rev, inv_inv, mul_smul]

/-- For a functional with `l 1 = 1`, a natural invariant function is its own average. -/
theorem average_eq_self {l : Module.Dual k H} (hl : l 1 = 1)
    {f : ∀ R : CommAlgCat.{a} k, X R → R}
    (hf : f ∈ naturalInvariants m
      fun R (g : (pointsFunctor (R := k) (H := H)).obj R) x ↦ g • x) :
    average m l f = f := by
  funext R x
  rw [average_eq_contract, (mem_naturalInvariants.mp hf).2 _ _ _,
    ← (mem_naturalInvariants.mp hf).1, incl_apply, contract_tmul, hl, one_smul]

/-- The average commutes with the pullback along a natural equivariant map. -/
theorem average_comp (l : Module.Dual k H) {Y : CommAlgCat.{a} k → Type*}
    [∀ R, MulAction ((pointsFunctor (R := k) (H := H)).obj R) (Y R)]
    {m' : ∀ {R S : CommAlgCat.{a} k}, (R ⟶ S) → Y R → Y S} (t : ∀ R, X R → Y R)
    (ht : ∀ {R S : CommAlgCat.{a} k} (b : R ⟶ S) x, t S (m b x) = m' b (t R x))
    (ht' : ∀ R (g : (pointsFunctor (R := k) (H := H)).obj R) x, t R (g • x) = g • t R x)
    (f : ∀ R : CommAlgCat.{a} k, Y R → R) (R : CommAlgCat.{a} k) (x : X R) :
    average m l (fun R x ↦ f R (t R x)) R x = average m' l f R (t R x) := by
  rw [average_eq_contract, average_eq_contract, ht', ht]

end Average

end

end TauCeti.InvariantWordAlgebra
