/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

/-!
# Constant finite groups

Let `G` be a finite group and `R` a commutative ring. The coordinate ring of the constant
`R`-group associated to `G` is the function algebra `G → R`. We construct it intrinsically as
the finite Hopf dual of the group algebra `R[G]`. This supplies its Hopf structure without making
choices and proves that its underlying algebra is finite étale over `R`.

The formulas below identify multiplication, comultiplication, counit, and antipode with the usual
pointwise product, group multiplication, identity, and inversion. Evaluation at a group element is
then an algebra point, and these evaluations multiply exactly as the elements of `G` do. Apart from
the antipode and the functoriality, these results only use the monoid structure of `G`, and are
stated for a finite monoid.

## Main declarations

* `TauCeti.ConstantGroup.coordinateRing`: the Hopf algebra of functions on a finite group.
* `TauCeti.ConstantGroup.finiteTypeCoordinateHopfAlgebra`: the same Hopf algebra, bundled as a
  finite-type Hopf algebra.
* `TauCeti.ConstantGroup.functionAlgEquiv`: its canonical equivalence with `G → R`.
* `TauCeti.ConstantGroup.eval`: evaluation at a group element as an algebra homomorphism.
* `TauCeti.ConstantGroup.delta`: the indicator function of a group element, an idempotent
  (`TauCeti.ConstantGroup.isIdempotentElem_delta`).
* `TauCeti.ConstantGroup.eval_delta_self`, `TauCeti.ConstantGroup.eval_delta_of_ne`: the values of
  the indicator functions.
* `TauCeti.ConstantGroup.ringHom_eq_of_map_delta_eq_one`: a ring homomorphism sending the indicator
  function of `g` to `1` factors through evaluation at `g`.
* `TauCeti.ConstantGroup.eq_sum_smul_delta`: the expansion in indicator functions.
* `TauCeti.ConstantGroup.completeOrthogonalIdempotents_map_delta`: the values of a ring
  homomorphism at the indicator functions.
* `TauCeti.ConstantGroup.comul_delta`, `TauCeti.ConstantGroup.ofConv_delta_one`: the coalgebra
  structure on indicator functions, with the counit in its simp-normal form.
* `TauCeti.ConstantGroup.toPoints`: the monoid homomorphism from `G` to its algebra points.
* `TauCeti.ConstantGroup.ofConv_one_eq_ofId_comp_eval` and
  `TauCeti.ConstantGroup.ofConv_mul_ofId_comp_eval` give the unit and product of evaluation points
  over a commutative algebra.
* `TauCeti.ConstantGroup.coordinateBialgHom`: contravariant pullback along a group homomorphism.

* `TauCeti.ConstantGroup.completeOrthogonalIdempotents_comp_delta`: the images of the indicator
  functions form a complete family of orthogonal idempotents.
* `TauCeti.ConstantGroup.algHom_ext_of_pieces`: two algebra maps into `A` agree if they agree
  after every map from `A` that makes a given point of the constant group constant.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), Section 2.a.
-/

public section

open scoped TensorProduct

namespace TauCeti.ConstantGroup

universe u v w

variable (R : Type u) [CommRing R] (G : Type v) [Finite G]

/-- The coordinate ring of the constant group attached to a finite group `G` over `R`.

It is defined as the finite Hopf dual of the group algebra. -/
abbrev coordinateRing := ConvolutionDual R (MonoidAlgebra R G)

/-- The underlying linear equivalence between the coordinate ring and the algebra of functions
on `G`. -/
noncomputable def functionLinearEquiv : coordinateRing R G ≃ₗ[R] (G → R) := by
  classical
  exact (WithConv.linearEquiv R _).trans (MonoidAlgebra.basis G R).dualBasis.equivFun

@[simp]
theorem functionLinearEquiv_apply (f : coordinateRing R G) (g : G) :
    functionLinearEquiv R G f g = f.ofConv (MonoidAlgebra.single g 1) := by
  classical
  exact (MonoidAlgebra.basis G R).dualBasis_equivFun f.ofConv g

private theorem functionLinearEquiv_map_one :
    functionLinearEquiv R G (1 : coordinateRing R G) = 1 := by
  ext g
  simp [functionLinearEquiv_apply]

private theorem functionLinearEquiv_map_mul (f h : coordinateRing R G) :
    functionLinearEquiv R G (f * h) = functionLinearEquiv R G f * functionLinearEquiv R G h := by
  ext g
  rw [Pi.mul_apply]
  simp [functionLinearEquiv_apply, LinearMap.convMul_apply]

/-- The coordinate ring of a finite constant group is canonically the function algebra `G → R`.
-/
noncomputable def functionAlgEquiv : coordinateRing R G ≃ₐ[R] (G → R) :=
  AlgEquiv.ofLinearEquiv (functionLinearEquiv R G) (functionLinearEquiv_map_mul R G)

@[simp]
theorem functionAlgEquiv_apply (f : coordinateRing R G) (g : G) :
    functionAlgEquiv R G f g = f.ofConv (MonoidAlgebra.single g 1) := by
  simp [functionAlgEquiv, functionLinearEquiv_apply]

/-- The coordinate ring of the constant group of a finite group `G` has rank the order of `G`
over `R`. -/
@[simp]
theorem finrank_coordinateRing [Nontrivial R] :
    Module.finrank R (coordinateRing R G) = Nat.card G := by
  have := Fintype.ofFinite G
  rw [(functionLinearEquiv R G).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- The coordinate ring of a finite constant group is a free module over the base ring, with basis
the indicator functions of the elements of the group. -/
instance instModuleFree : Module.Free R (coordinateRing R G) :=
  .of_equiv (functionLinearEquiv R G).symm

/-- The coordinate ring of a finite constant group is finite étale over the base ring. -/
noncomputable instance instEtale : Algebra.Etale R (coordinateRing R G) :=
  Algebra.Etale.of_equiv (functionAlgEquiv R G).symm

/-- Evaluation at a group element, regarded as an algebra point of the constant group. -/
noncomputable def eval (g : G) : coordinateRing R G →ₐ[R] R :=
  (Pi.evalAlgHom R (fun _ : G ↦ R) g).comp (functionAlgEquiv R G).toAlgHom

@[simp]
theorem eval_apply (g : G) (f : coordinateRing R G) :
    eval R G g f = functionAlgEquiv R G f g := by
  simp [eval]

/-- The indicator function of `g`, as an element of the coordinate ring of the constant group:
the coordinate functional of `g` on the group algebra. -/
noncomputable def delta (g : G) : coordinateRing R G :=
  WithConv.toConv ((MonoidAlgebra.basis G R).coord g)

/-- Under the identification of the coordinate ring with `G → R`, the element `delta R G g` is the
indicator function of `g`. -/
@[simp]
theorem functionAlgEquiv_delta [DecidableEq G] (g : G) :
    functionAlgEquiv R G (delta R G g) = Pi.single g 1 := by
  ext h
  simp [delta, ← MonoidAlgebra.basis_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The value of the indicator function of `g` at `g` is `1`. -/
theorem eval_delta_self (g : G) : eval R G g (delta R G g) = 1 := by
  classical
  rw [eval_apply, functionAlgEquiv_delta, Pi.single_eq_same]

/-- The value of the indicator function of `h` at `g ≠ h` is `0`. -/
theorem eval_delta_of_ne {g h : G} (hgh : g ≠ h) : eval R G g (delta R G h) = 0 := by
  classical
  rw [eval_apply, functionAlgEquiv_delta, Pi.single_eq_of_ne hgh]

/-- The indicator function of `g` is idempotent. -/
theorem isIdempotentElem_delta (g : G) : IsIdempotentElem (delta R G g) := by
  classical
  refine isIdempotentElem_iff.mpr ((functionAlgEquiv R G).injective ?_)
  rw [map_mul, functionAlgEquiv_delta, ← Pi.single_mul, mul_one]

omit [Finite G] in
/-- The indicator function of `g` takes the value `1` at `g` and `0` elsewhere. This is the
simp-normal form of its values. -/
@[simp]
theorem ofConv_delta_single [DecidableEq G] (g h : G) :
    (delta R G g).ofConv (MonoidAlgebra.single h 1) = if h = g then 1 else 0 := by
  simp [delta, ← MonoidAlgebra.basis_apply, Finsupp.single_apply, eq_comm]

/-- A function on `G` is the sum of its values times the indicator functions. -/
theorem eq_sum_smul_delta [Fintype G] (x : coordinateRing R G) :
    x = ∑ g, functionAlgEquiv R G x g • delta R G g := by
  classical
  apply (functionAlgEquiv R G).injective
  simpa only [map_sum, map_smul, functionAlgEquiv_delta] using
    pi_eq_sum_univ' (functionAlgEquiv R G x)

/-- The values of a ring homomorphism at the indicator functions are complete orthogonal
idempotents. -/
theorem completeOrthogonalIdempotents_map_delta [Fintype G] {S : Type*} [Semiring S]
    (f : coordinateRing R G →+* S) :
    CompleteOrthogonalIdempotents fun g ↦ f (delta R G g) := by
  classical
  convert (CompleteOrthogonalIdempotents.single fun _ : G ↦ R).map
    (f.comp (functionAlgEquiv R G).symm.toRingEquiv.toRingHom) using 1
  ext g
  simp [← functionAlgEquiv_delta]

section Monoid

variable [Monoid G]

/-- Comultiplication on the coordinate ring is dual to multiplication in `G`. -/
theorem comul_apply (f : coordinateRing R G) (g h : G) :
    ConvolutionDual.dualDistribEquiv R (MonoidAlgebra R G) (Coalgebra.comul f)
        (MonoidAlgebra.single g 1 ⊗ₜ[R] MonoidAlgebra.single h 1) =
      functionAlgEquiv R G f (g * h) := by
  rw [ConvolutionDual.dualDistribEquiv_comul_apply, functionAlgEquiv_apply]
  simp

/-- The counit of the coordinate ring is evaluation at the identity of `G`. -/
theorem counit_apply (f : coordinateRing R G) :
    Coalgebra.counit (R := R) f = functionAlgEquiv R G f 1 := by
  rw [ConvolutionDual.counit_apply, functionAlgEquiv_apply]
  rw [MonoidAlgebra.one_def]

omit [Finite G] in
/-- The indicator function of `g` takes the value `1` at the identity exactly when `g = 1`. This is
the simp-normal form of its counit. -/
@[simp]
theorem ofConv_delta_one [DecidableEq G] (g : G) :
    (delta R G g).ofConv 1 = if g = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, ofConv_delta_single]
  simp only [eq_comm]

omit [Monoid G] in
private theorem dualDistribEquiv_apply_single
    (w : coordinateRing R G ⊗[R] coordinateRing R G) (g h : G) :
    ConvolutionDual.dualDistribEquiv R (MonoidAlgebra R G) w
        (MonoidAlgebra.single g 1 ⊗ₜ[R] MonoidAlgebra.single h 1) =
      Algebra.TensorProduct.lift (eval R G g) (eval R G h) (fun _ _ ↦ .all _ _) w := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (fun a b ↦ a + b) hx hy
  | tmul f k =>
      rw [ConvolutionDual.dualDistribEquiv_tmul_apply]
      simp [eval_apply]

/-- Evaluation points multiply according to multiplication in `G`. -/
theorem eval_mul (g h : G) :
    WithConv.toConv (eval R G (g * h)) =
      WithConv.toConv (eval R G g) * WithConv.toConv (eval R G h) := by
  symm
  apply WithConv.ofConv_injective
  ext f
  rw [AlgHom.convMul_apply, eval_apply]
  rw [← dualDistribEquiv_apply_single R G]
  simpa only [functionAlgEquiv_apply] using comul_apply R G f g h

/-- Evaluation at the identity is the identity element among algebra points. -/
theorem eval_one : WithConv.toConv (eval R G (1 : G)) = 1 := by
  apply WithConv.ofConv_injective
  ext f
  rw [eval_apply, AlgHom.convOne_apply]
  simpa using (counit_apply R G f).symm

/-- Evaluation at the identity is the counit of the coordinate ring. -/
@[simp]
theorem eval_one_eq_counitAlgHom :
    eval R G (1 : G) = Bialgebra.counitAlgHom R (coordinateRing R G) := by
  ext f
  simpa using (counit_apply R G f).symm

/-- A finite monoid maps canonically to the monoid of algebra points of its constant monoid. -/
noncomputable def toPoints : G →* WithConv (coordinateRing R G →ₐ[R] R) where
  toFun g := WithConv.toConv (eval R G g)
  map_one' := eval_one R G
  map_mul' g h := eval_mul R G g h

@[simp]
theorem toPoints_apply (g : G) : (toPoints R G g).ofConv = eval R G g := by
  simp [toPoints]

/-- The convolution unit over `A` is evaluation at the identity followed by the structure map. -/
@[simp]
theorem ofConv_one_eq_ofId_comp_eval {R G A : Type*} [CommRing R] [Finite G] [Monoid G]
    [CommSemiring A] [Algebra R A] :
    (1 : WithConv (coordinateRing R G →ₐ[R] A)).ofConv =
      (Algebra.ofId R A).comp (eval R G 1) := by
  let p := (AlgHom.mapValue (Algebra.ofId R A)).comp (toPoints R G)
  simpa only [p, MonoidHom.comp_apply, AlgHom.mapValue_apply, toPoints_apply,
    WithConv.ofConv_toConv] using congrArg WithConv.ofConv (map_one p).symm

/-- The convolution product of two evaluation points over `A` evaluates at their product. -/
@[simp]
theorem ofConv_mul_ofId_comp_eval {R G A : Type*} [CommRing R] [Finite G] [Monoid G]
    [CommSemiring A] [Algebra R A] (a b : G) :
    (WithConv.toConv ((Algebra.ofId R A).comp (eval R G a)) *
      WithConv.toConv ((Algebra.ofId R A).comp (eval R G b))).ofConv =
      (Algebra.ofId R A).comp (eval R G (a * b)) := by
  let p := (AlgHom.mapValue (Algebra.ofId R A)).comp (toPoints R G)
  simpa only [p, MonoidHom.comp_apply, AlgHom.mapValue_apply, toPoints_apply,
    WithConv.ofConv_toConv] using congrArg WithConv.ofConv (map_mul p a b).symm

/-- Over a nontrivial base ring, evaluation distinguishes the elements of the constant monoid. -/
theorem toPoints_injective [Nontrivial R] : Function.Injective (toPoints R G) := by
  intro g h hgh
  have hmaps := congrArg WithConv.ofConv hgh
  rw [toPoints_apply, toPoints_apply] at hmaps
  apply Pi.evalAlgHom_injective R G R
  ext f
  obtain ⟨x, rfl⟩ := (functionAlgEquiv R G).surjective f
  simpa only [eval_apply, Pi.evalAlgHom_apply] using DFunLike.congr_fun hmaps x

end Monoid

section Group

variable [Group G]

/-- The coordinate Hopf algebra of the constant group `G` over `R`, as a finite-type Hopf
algebra. -/
noncomputable abbrev finiteTypeCoordinateHopfAlgebra : FiniteTypeCommHopfAlgCat.{u, max u v} R :=
  FiniteTypeCommHopfAlgCat.of R (coordinateRing R G)

/-- The antipode of the coordinate ring sends a function `f` to `g ↦ f (g⁻¹)`. -/
theorem antipode_apply (f : coordinateRing R G) (g : G) :
    functionAlgEquiv R G (HopfAlgebra.antipode R f) g = functionAlgEquiv R G f g⁻¹ := by
  rw [functionAlgEquiv_apply, ConvolutionDual.antipode_apply,
    MonoidAlgebra.antipode_single, functionAlgEquiv_apply]
  simp

/-- The comultiplication of the indicator function of `g` splits `g` into all products
`h * (h⁻¹ * g)`. -/
theorem comul_delta [Fintype G] (g : G) :
    Coalgebra.comul (R := R) (delta R G g) =
      ∑ h, delta R G h ⊗ₜ[R] delta R G (h⁻¹ * g) := by
  classical
  apply (ConvolutionDual.dualDistribEquiv R (MonoidAlgebra R G)).injective
  refine ((MonoidAlgebra.basis G R).tensorProduct (MonoidAlgebra.basis G R)).ext fun x ↦ ?_
  rw [Module.Basis.tensorProduct_apply', MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply,
    comul_apply, map_sum, LinearMap.sum_apply]
  simp only [ConvolutionDual.dualDistribEquiv_tmul_apply, ← functionAlgEquiv_apply,
    functionAlgEquiv_delta, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, eq_inv_mul_iff_mul_eq]

section Functoriality

variable (H : Type w) [Group H] [Finite H]

/-- A group homomorphism induces a contravariant bialgebra morphism of constant-group coordinate
rings. -/
noncomputable def coordinateBialgHom (f : G →* H) :
    coordinateRing R H →ₐc[R] coordinateRing R G :=
  ConvolutionDual.map R (MonoidAlgebra.mapDomainBialgHom R f)

/-- The underlying algebra homomorphism of `coordinateBialgHom`. -/
noncomputable def coordinateMap (f : G →* H) : coordinateRing R H →ₐ[R] coordinateRing R G :=
  (coordinateBialgHom R G H f).toAlgHom

/-- The algebra homomorphism underlying `coordinateBialgHom` is `coordinateMap`. -/
@[simp]
theorem coordinateBialgHom_toAlgHom (f : G →* H) :
    (coordinateBialgHom R G H f).toAlgHom = coordinateMap R G H f := by
  unfold coordinateMap
  rfl

/-- The bialgebra morphism `coordinateBialgHom` acts on elements as its underlying algebra
homomorphism `coordinateMap`. -/
@[simp]
theorem coordinateBialgHom_apply (f : G →* H) (a : coordinateRing R H) :
    coordinateBialgHom R G H f a = coordinateMap R G H f a :=
  (rfl)

/-- Under `functionAlgEquiv`, the coordinate map is precomposition by the group homomorphism. -/
theorem functionAlgEquiv_coordinateMap_apply (f : G →* H) (a : coordinateRing R H) (g : G) :
    functionAlgEquiv R G (coordinateMap R G H f a) g = functionAlgEquiv R H a (f g) := by
  simp [coordinateMap, coordinateBialgHom, functionAlgEquiv_apply]

/-- The coordinate map induced by the identity group homomorphism is the identity. -/
@[simp]
theorem coordinateMap_id :
    coordinateMap R G G (MonoidHom.id G) = AlgHom.id R (coordinateRing R G) := by
  apply DFunLike.ext
  intro a
  apply (functionAlgEquiv R G).injective
  ext g
  rw [functionAlgEquiv_coordinateMap_apply]
  rfl

/-- Coordinate maps reverse composition of group homomorphisms. -/
@[simp]
theorem coordinateMap_comp (K : Type*) [Group K] [Finite K]
    (f : G →* H) (q : H →* K) :
    coordinateMap R G K (q.comp f) =
      (coordinateMap R G H f).comp (coordinateMap R H K q) := by
  apply DFunLike.ext
  intro a
  apply (functionAlgEquiv R G).injective
  ext g
  rw [AlgHom.comp_apply, functionAlgEquiv_coordinateMap_apply,
    functionAlgEquiv_coordinateMap_apply,
    functionAlgEquiv_coordinateMap_apply]
  rfl

/-- Evaluation is natural with respect to the coordinate map induced by a group homomorphism. -/
@[simp]
theorem eval_comp_coordinateMap (f : G →* H) (g : G) :
    (eval R G g).comp (coordinateMap R G H f) = eval R H (f g) := by
  ext a
  rw [AlgHom.comp_apply, eval_apply, functionAlgEquiv_coordinateMap_apply, eval_apply]

end Functoriality

end Group

section
universe w₁

variable {R Γ : Type*} {A : Type w₁} [CommRing R]

/-- Multiplication by a delta function retains only the value at its support. -/
theorem mul_delta [Finite Γ] (x : coordinateRing R Γ) (γ : Γ) :
    x * delta R Γ γ = algebraMap R _ (eval R Γ γ x) * delta R Γ γ := by
  classical
  have h := (functionAlgEquiv R Γ).mul_symm_single_one γ x
  rwa [← functionAlgEquiv_delta, AlgEquiv.symm_apply_apply, ← eval_apply] at h

/-- A ring homomorphism from the functions on `Γ` that sends the indicator function of `γ` to `1`
factors through evaluation at `γ`. -/
theorem ringHom_eq_of_map_delta_eq_one [Finite Γ] {B : Type*} [NonAssocSemiring B]
    {ψ : coordinateRing R Γ →+* B} {γ : Γ} (h : ψ (delta R Γ γ) = 1) :
    ψ = (ψ.comp (algebraMap R _)).comp (eval R Γ γ).toRingHom := by
  ext f
  have hf := mul_delta f γ
  simpa [h] using congrArg ψ hf

/-- Images of the delta functions form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_comp_delta [Semiring A] [Algebra R A] [Fintype Γ]
    (g : coordinateRing R Γ →ₐ[R] A) :
    CompleteOrthogonalIdempotents (g ∘ delta R Γ) := by
  classical
  have he := (CompleteOrthogonalIdempotents.single (fun _ : Γ ↦ R)).map
    (g.comp (functionAlgEquiv R Γ).symm.toAlgHom).toRingHom
  convert he using 1
  funext γ
  simp [← functionAlgEquiv_delta]

variable [CommRing A] [Algebra R A] [Finite Γ] {H : Type*} [Semiring H] [Algebra R H]

/-- Two homomorphisms to `A` are equal if they are equal on each piece of `A` on which a given point
of the constant group is constant. -/
theorem algHom_ext_of_pieces (g : coordinateRing R Γ →ₐ[R] A) {f f' : H →ₐ[R] A}
    (hf : ∀ (B : Type w₁) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (γ : Γ),
      φ.comp g = (Algebra.ofId R B).comp (eval R Γ γ) → φ.comp f = φ.comp f') : f = f' := by
  classical
  have := Fintype.ofFinite Γ
  apply AlgHom.ext
  intro h
  apply (completeOrthogonalIdempotents_comp_delta g).bijective_pi.1
  funext γ
  let I := Ideal.span {1 - g (delta R Γ γ)}
  refine DFunLike.congr_fun (hf (A ⧸ I) (Ideal.Quotient.mkₐ R I) γ ?_) h
  ext x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply,
    ← (Ideal.Quotient.mkₐ R I).commutes, Ideal.Quotient.mkₐ_eq_mk]
  apply Ideal.Quotient.eq.mpr
  have he : IsIdempotentElem (g (delta R Γ γ)) :=
    (completeOrthogonalIdempotents_comp_delta g).idem γ
  dsimp only [I]
  rw [← he.ker_toSpanSingleton_eq_span, LinearMap.mem_ker,
    LinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [sub_mul, sub_eq_zero]
  simpa only [map_mul, AlgHom.commutes] using congrArg g (mul_delta x γ)

end

end TauCeti.ConstantGroup
