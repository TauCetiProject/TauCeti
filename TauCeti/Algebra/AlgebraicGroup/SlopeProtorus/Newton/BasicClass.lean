/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Existence
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.LocalField
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Central
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Semilinear

/-!
# Basic classes in Kottwitz's set

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` its arithmetic Frobenius, and `G` an affine group over `E`. A class in Kottwitz's
set `B(G)` is *basic* if the Newton morphism `ν_b : D → G_{Breve E}` of an element `b` of the class
is central (`TauCeti.HopfAlgebra.IsCentralPoint`), that is, if it factors through the center of `G`.
This does not depend on `b`, and for a basic class neither does `ν_b`.

For `G` geometrically connected of finite type, `b` is basic exactly when the isocrystal attached to
`b` and the adjoint representation has only the slope `0`. For `G = GL_n` it is basic exactly when
the isocrystal of rank `n` attached to `b` has only one slope.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.IsBasic`: the basic classes in `B(G)`.

## Main results

All names are in the namespace `TauCeti.MaxUnramifiedCompletion.KottwitzSet`.

* `isBasic_mk_iff`, `isBasic_mk_iff_forall_mem_centerDefiningIdeal`: the class of `b` is basic if
  and only if `ν_b` is central, or equivalently factors through the center.
* `isBasic_mk_iff_centralizerHopfIdeal_eq_bot`: the class of `b` is basic if and only if the
  centralizer of `ν_b` is all of `G_{Breve E}`.
* `IsBasic.newtonHom_eq`: elements of one basic class have the same Newton morphism.
* `isBasic_mk_one`, `isBasic_of_isCocomm`: the class of `1` is basic, and if `G` is commutative,
  then every class is basic.
* `isBasic_mk_iff_slopeSpace_adjoint_eq_top`: the criterion in terms of the adjoint representation.
* `IsBasic.mapDomain`, `IsBasic.of_mapDomain`: basic classes under a homomorphism `G → G'` which is
  dominant, respectively has central kernel. `isBasic_mapDomain_iff` combines the two.
* `IsBasic.of_mapDomain_of_surjective`: a class of a closed subgroup of `G'` is basic if its image
  in `B(G')` is basic.
* `isBasic_mk_of_slopeSpace_eq_top`, `isBasic_mk_iff_exists_slopeSpace_standardComodule_eq_top`:
  `b` is basic if it has only one slope on a faithful representation, and for `GL_n` this is an
  equivalence for the standard representation.
* `isBasic_mk_iff_exists_forall_eq_of_hasNewtonSlopes`: the class of an invertible matrix `b` is
  basic if and only if all Newton slopes of `x ↦ b σ(x)` are equal. For a diagonal matrix with
  entries `π ^ μ i` this is `isBasic_mk_diagonal_zpow_iff`.
* `isBasic_iff_isBasic_twistedConjClassesEquiv`: for `GL_n` this notion of a basic class agrees with
  `MonoidHom.TwistedConjClasses.IsBasic` for the classes of invertible matrices.
* `kottwitzInvariant_twistedConjClassesEquiv_mk`: the Kottwitz invariant of the class of a point of
  `GL_n` is the order of its determinant.
* `bijOn_kottwitzInvariant_isBasic_generalLinear`: for `n ≠ 0` the basic classes in `B(GL_n)`
  correspond to the integers under the Kottwitz invariant.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.2.
-/

public section

open CategoryTheory ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion.KottwitzSet

universe u w

section Definition

variable {E H : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]

/-- **Basic classes.** A class in Kottwitz's set `B(G)` is *basic* if the Newton morphism
`ν_b : D → G_{Breve E}` of its elements `b` is central, that is, if it factors through the
scheme-theoretic center of `G`. -/
def IsBasic (x : KottwitzSet E H) : Prop :=
  MonoidHom.TwistedConjClasses.lift
    -- The explicit arguments keep Lean from searching for ring structures on `Breve E`.
    (fun b : WithConv (H →ₐ[E] Breve E) ↦ HopfAlgebra.IsCentralPoint (R := Breve E)
      (H := Breve E ⊗[E] H) (toConv (newtonHom b).toAlgHom))
    (fun g b ↦ by
      have h := HopfAlgebra.isCentralPoint_mapDomain_bialgEquiv_iff (R := Breve E)
        (HopfAlgebra.pointConjugationBialgEquiv (AlgHom.baseChangePointsMulEquiv (K := Breve E) g))
        (toConv (newtonHom b).toAlgHom)
      rw [BialgHom.mapDomain_apply, ofConv_toConv, ← BialgHom.comp_toAlgHom,
        ← newtonHom_mul_mul_mapValue_inv] at h
      exact propext h) x

/-- The class of `b` is basic exactly when `ν_b` is central. -/
@[simp]
theorem isBasic_mk_iff {b : WithConv (H →ₐ[E] Breve E)} :
    IsBasic (.mk _ b : KottwitzSet E H) ↔
      HopfAlgebra.IsCentralPoint (R := Breve E) (H := Breve E ⊗[E] H)
        (toConv (newtonHom b).toAlgHom) :=
  iff_of_eq (MonoidHom.TwistedConjClasses.lift_mk ..)

/-- **The class of `b` is basic exactly when `ν_b` factors through the center of `G`**: it kills the
functions on `G` that vanish on the center. -/
theorem isBasic_mk_iff_forall_mem_centerDefiningIdeal {b : WithConv (H →ₐ[E] Breve E)} :
    IsBasic (.mk _ b : KottwitzSet E H) ↔
      ∀ x ∈ CommHopfAlgCat.centerDefiningIdeal (.of E H), newtonHom b (1 ⊗ₜ x) = 0 :=
  isBasic_mk_iff.trans <|
    CommHopfAlgCat.isCentralPoint_iff_forall_mem_centerDefiningIdeal (K := Breve E) (H := H) _

/-- The class of `b` is basic if and only if the centralizer of the Newton morphism `ν_b` is all of
`G_{Breve E}`, that is, its ideal is zero. -/
theorem isBasic_mk_iff_centralizerHopfIdeal_eq_bot {b : WithConv (H →ₐ[E] Breve E)} :
    IsBasic (.mk _ b : KottwitzSet E H) ↔
      BialgHom.centralizerHopfIdeal (R := Breve E) (H := Breve E ⊗[E] H) (newtonHom b) = ⊥ :=
  isBasic_mk_iff.trans
    (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint (R := Breve E)
      (H := Breve E ⊗[E] H) _).symm

/-- **For a basic class the Newton morphism is an invariant of the class**, and not only its
conjugacy class. -/
theorem IsBasic.newtonHom_eq {b b' : WithConv (H →ₐ[E] Breve E)}
    (hb : IsBasic (.mk _ b : KottwitzSet E H))
    (h : (.mk _ b : KottwitzSet E H) = .mk _ b') : newtonHom b = newtonHom b' := by
  obtain ⟨g, rfl⟩ := MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mp h.symm
  rw [newtonHom_mul_mul_mapValue_inv]
  refine BialgHom.coe_toAlgHom_injective ?_
  rw [BialgHom.comp_toAlgHom, HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
  exact (HopfAlgebra.IsCentralPoint.comp_pointConjugationAlgHom_eq_self (R := Breve E)
    (H := Breve E ⊗[E] H) (isBasic_mk_iff.mp hb) _).symm

variable (E H) in
/-- The class of the unit element is basic. -/
theorem isBasic_mk_one : IsBasic (.mk _ 1 : KottwitzSet E H) := by
  -- The Newton morphism of `1` is trivial, and functions vanishing on the center vanish at `1`.
  refine isBasic_mk_iff_forall_mem_centerDefiningIdeal.mpr fun x hx ↦ ?_
  rw [newtonHom_one, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply,
    TensorProduct.counit_tmul, HopfIdeal.counit_eq_zero _ hx, zero_smul, map_zero]

/-- **Every class is basic if `G` is commutative**, for instance if `G` is a torus. -/
theorem isBasic_of_isCocomm [Coalgebra.IsCocomm E H] (x : KottwitzSet E H) : x.IsBasic := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  exact isBasic_mk_iff.mpr <|
    HopfAlgebra.isCentralPoint_of_isCocomm (R := Breve E) (H := Breve E ⊗[E] H) _

end Definition

/-- **Dominant homomorphisms preserve basic classes.** Let `f` be the coordinate map of a
homomorphism `G → G'`. If `f` is injective, then `B(G) → B(G')` sends basic classes to basic
classes. -/
theorem IsBasic.mapDomain {E : Type*} {H H' : Type w} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
    [CommRing H'] [HopfAlgebra E H'] {f : H' →ₐc[E] H} (hf : Function.Injective f)
    {x : KottwitzSet E H} (hx : x.IsBasic) :
    IsBasic (AlgHom.TwistedConjClasses.mapDomain _ f x) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, isBasic_mk_iff, ← newtonHom_comp_map]
  exact (isBasic_mk_iff.mp hx).comp_tensorProduct_map_of_injective hf

/-- **Basic classes can be tested on a larger group.** Let `f` be the surjective coordinate map of a
closed immersion `G → G'`. If the image in `B(G')` of a class in `B(G)` is basic, then the class is
basic. The converse fails, for instance for a maximal torus of `GL_2`. -/
theorem IsBasic.of_mapDomain_of_surjective {E : Type*} {H H' : Type w} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
    [CommRing H'] [HopfAlgebra E H'] {f : H' →ₐc[E] H} (hf : Function.Surjective f)
    {x : KottwitzSet E H} (hx : IsBasic (AlgHom.TwistedConjClasses.mapDomain _ f x)) :
    x.IsBasic := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, isBasic_mk_iff, ← newtonHom_comp_map] at hx
  refine isBasic_mk_iff.mpr ((HopfAlgebra.isCentralPoint_def _).mpr fun B _ _ φ g ↦ ?_)
  let F := Bialgebra.TensorProduct.map (BialgHom.id (Breve E) (Breve E)) f
  have hF : Function.Surjective F := by
    rw [BialgHom.coe_tensorProduct_map_id]
    exact LinearMap.lTensor_surjective _ hf
  refine Commute.of_map (BialgHom.mapDomain_injective_of_surjective F hF) ?_
  rw [BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    ← BialgHom.comp_toAlgHom]
  exact (HopfAlgebra.isCentralPoint_def _).mp hx φ (BialgHom.mapDomain F g)

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]}

/-- **A class with only one slope on a faithful representation is basic.** -/
theorem isBasic_mk_of_slopeSpace_eq_top {H V : Type u} [CommRing H] [HopfAlgebra E H]
    [AddCommMonoid V] [Module E V] [Comodule E H V]
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) (hπ : Irreducible π)
    {b : WithConv (H →ₐ[E] Breve E)} {q : ℚ}
    (hq : (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
      (algebraMap E (Breve E) π) q = ⊤) :
    IsBasic (.mk _ b : KottwitzSet E H) :=
  isBasic_mk_iff.mpr <|
    BialgHom.isCentralPoint_of_weightSpace_eq_top _ hV ((weightSpace_newtonHom b hπ V q).trans hq)

section Connected

variable {G : FiniteTypeCommHopfAlgCat.{u, u} E}

attribute [local instance] Derivation.adjointComodule

/-- **The adjoint criterion for basic classes.** Let `G` be a geometrically connected affine
group of finite type over `E`. The class of `b` is basic if and only if the isocrystal attached to
`b` and the adjoint representation `Lie G` has only the slope `0`, that is, its subspace of slope
`0` is everything. -/
theorem isBasic_mk_iff_slopeSpace_adjoint_eq_top
    (hG : geometricallyConnectedCommHopfAlgProperty E G.obj) (hπ : Irreducible π)
    {b : WithConv (G →ₐ[E] Breve E)} :
    IsBasic (.mk _ b : KottwitzSet E G) ↔
      (Comodule.semilinearEndOfPoint (Module.Dual E (Bialgebra.CotangentSpace E G))
        (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace (algebraMap E (Breve E) π) 0 = ⊤ := by
  rw [← weightSpace_newtonHom b hπ, isBasic_mk_iff, ofAdd_zero,
    BialgHom.isCentralPoint_iff_weightSpace_adjoint_eq_top _ hG]

/-- **Basic classes can be tested modulo a central subgroup.** Let `G` be a geometrically
connected affine group of finite type over `E`, and let `f` be the coordinate map of a homomorphism
`G → G'` with central kernel, for instance `G → G / Z(G)`. A class in `B(G)` with basic image in
`B(G')` is basic. -/
theorem IsBasic.of_mapDomain (hG : geometricallyConnectedCommHopfAlgProperty E G.obj)
    {K : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E K] {f : K ⟶ G.obj}
    (hf : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral) {x : KottwitzSet E G}
    (hx : IsBasic (AlgHom.TwistedConjClasses.mapDomain _ f.hom x)) : x.IsBasic := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, isBasic_mk_iff, ← newtonHom_comp_map] at hx
  exact isBasic_mk_iff.mpr (BialgHom.isCentralPoint_of_comp_map _ hG hf hx)

/-- **Basic classes under a central quotient.** Let `G` be a geometrically connected affine group of
finite type over `E`, and let `f` be the coordinate map of a surjective homomorphism `G → G'` with
central kernel. A class in `B(G)` is basic exactly when its image in `B(G')` is basic. -/
theorem isBasic_mapDomain_iff (hG : geometricallyConnectedCommHopfAlgProperty E G.obj)
    {K : _root_.CommHopfAlgCat.{u} E} {f : K ⟶ G.obj} (hf : Function.Injective f.hom)
    (hc : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral) {x : KottwitzSet E G} :
    IsBasic (AlgHom.TwistedConjClasses.mapDomain _ f.hom x) ↔ x.IsBasic := by
  have : Algebra.FiniteType E K := CommHopfAlgCat.finiteType_of_injective f hf
  exact ⟨.of_mapDomain hG hc, .mapDomain hf⟩

end Connected

section GeneralLinear

variable {n : ℕ} {b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)}

attribute [local instance] GeneralLinear.standardComodule

/-- **Basic classes of `GL_n`.** The class of `b ∈ GL_n(Breve E)` is basic if and only if the
isocrystal of rank `n` attached to `b` has only one slope. For `n = 0` every rational number is such
a slope. -/
theorem isBasic_mk_iff_exists_slopeSpace_standardComodule_eq_top (hπ : Irreducible π) :
    IsBasic (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) ↔
      ∃ q, (Comodule.semilinearEndOfPoint (Fin n → E) (frobenius E : Breve E →ₐ[E] Breve E)
        b).slopeSpace (algebraMap E (Breve E) π) q = ⊤ := by
  simp only [← weightSpace_newtonHom b hπ, isBasic_mk_iff,
    BialgHom.isCentralPoint_iff_exists_weightSpace_standardComodule_eq_top,
    Multiplicative.ofAdd.surjective.exists]

/-- **Basic classes of `GL_n` in terms of Newton slopes.** If the `σ`-semilinear map `x ↦ b σ(x)` of
an invertible matrix `b` over `Breve E` has the Newton slopes `s`, then the class of `b` is basic if
and only if all these slopes are equal. -/
theorem isBasic_mk_iff_exists_forall_eq_of_hasNewtonSlopes (hπ : Irreducible π) {ι : Type*}
    {s : ι → ℚ}
    (hs : (Matrix.mulVecSemilinear (frobenius E : Breve E →+* Breve E)
      (GeneralLinear.pointToGeneralLinear n b : Matrix (Fin n) (Fin n) (Breve E))).HasNewtonSlopes
        (algebraMap E (Breve E) π) s) :
    IsBasic (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) ↔
      ∃ q, ∀ i, s i = q := by
  rw [← AlgEquiv.toAlgHom_toRingHom] at hs
  have hs₁ := (GeneralLinear.hasNewtonSlopes_semilinearEndOfPoint_iff n).2 hs
  rw [isBasic_mk_iff_exists_slopeSpace_standardComodule_eq_top hπ]
  exact exists_congr fun q ↦ hs₁.slopeSpace_eq_top_iff (frobenius_valuation_eq (E := E))
    hπ.algebraMap_breve_ne_zero hπ.valuation_algebraMap_breve_lt_one.ne

/-- **The two notions of a basic class of `GL_n` agree**: a class in `B(GL_n)` has a central Newton
morphism if and only if the corresponding `σ`-conjugacy class of invertible matrices has a constant
tuple of Newton slopes. -/
theorem isBasic_iff_isBasic_twistedConjClassesEquiv (hπ : Irreducible π)
    (x : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) :
    x.IsBasic ↔ (GeneralLinear.twistedConjClassesEquiv n (frobenius E : Breve E →ₐ[E] Breve E)
      x).IsBasic (algebraMap E (Breve E) π) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  obtain ⟨s, hs⟩ : ∃ s : Fin n → ℚ, _ := ⟨_, hasNewtonSlopes_newtonVectorEquiv hπ
    (.mk _ (GeneralLinear.pointToGeneralLinear n b) : (Matrix.GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses)⟩
  rw [isBasic_mk_iff_exists_forall_eq_of_hasNewtonSlopes hπ
      (MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk.1 hs),
    ← Function.isConst_iff_exists_forall_eq, Function.isConst_iff,
    GeneralLinear.twistedConjClassesEquiv_mk, GeneralLinear.pointsMulEquiv_apply]
  rw [← AlgEquiv.toAlgHom_toRingHom] at hs
  exact (hs.isBasic_iff (frobenius_valuation_eq (E := E))
    hπ.valuation_algebraMap_breve_lt_one.ne).symm

/-- **The Kottwitz invariant of the class of a point of `GL_n`** over `Breve E` is the order of the
determinant of its matrix. -/
theorem kottwitzInvariant_twistedConjClassesEquiv_mk :
    kottwitzInvariant E (Fin n) (GeneralLinear.twistedConjClassesEquiv n
      (frobenius E : Breve E →ₐ[E] Breve E) (.mk _ b)) =
        (valuation (Breve E)).discreteNormalization.ord
          (GeneralLinear.pointsMulEquiv n b : Matrix (Fin n) (Fin n) (Breve E)).det := by
  rw [GeneralLinear.twistedConjClassesEquiv_mk]
  -- `kottwitzInvariant E` is defined for the coercion of `frobenius E` to a ring homomorphism, and
  -- the class here for the coercion through `E`-algebra homomorphisms. They agree by `rfl`
  -- (`AlgEquiv.toAlgHom_toRingHom`). One cannot rewrite with this equality here, since the type of
  -- the argument of `kottwitzInvariant E` contains the first coercion.
  exact MonoidHom.TwistedConjClasses.kottwitzInvariant_mk _ _

/-- **Basic classes in `B(GL_n)` correspond to integers.** For `n ≠ 0` the Kottwitz invariant
`b ↦ ord (det b)` is a bijection from the basic classes in `B(GL_n)` to `ℤ`. -/
theorem bijOn_kottwitzInvariant_isBasic_generalLinear [NeZero n] :
    Set.BijOn (fun x ↦ kottwitzInvariant E (Fin n) (GeneralLinear.twistedConjClassesEquiv n
        (frobenius E : Breve E →ₐ[E] Breve E) x))
      {x : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n) | x.IsBasic} Set.univ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  -- As above, the two coercions of `frobenius E` to a ring homomorphism agree by `rfl`.
  exact (bijOn_kottwitzInvariant_isBasic hπ).comp <| Equiv.bijOn _ fun x ↦
    (isBasic_iff_isBasic_twistedConjClassesEquiv hπ x).symm

/-- The class of a diagonal matrix with entries `π ^ μ i` in `B(GL_n)` is basic if and only if all
the exponents `μ i` are equal. For instance, the class of `diag(π, 1)` is not basic. -/
theorem isBasic_mk_diagonal_zpow_iff (hπ : Irreducible π) (μ : Fin n → ℤ)
    (hb : (GeneralLinear.pointToGeneralLinear n b : Matrix (Fin n) (Fin n) (Breve E)) =
      Matrix.diagonal fun i ↦ algebraMap E (Breve E) π ^ μ i) :
    IsBasic (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) ↔
      ∀ i j, μ i = μ j := by
  rw [isBasic_mk_iff_exists_forall_eq_of_hasNewtonSlopes hπ (s := fun i ↦ (μ i : ℚ))
    (by rw [hb]; exact LinearMap.hasNewtonSlopes_mulVecSemilinear_diagonal_zpow _ _ μ),
    ← Function.isConst_iff_exists_forall_eq, Function.isConst_iff]
  simp only [Int.cast_inj]

end GeneralLinear

end TauCeti.MaxUnramifiedCompletion.KottwitzSet
