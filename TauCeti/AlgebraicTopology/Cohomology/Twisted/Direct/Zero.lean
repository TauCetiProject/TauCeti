/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
import TauCeti.AlgebraicTopology.Singular.Twisted.Zero
import TauCeti.CategoryTheory.ConcreteCategory.Basic

/-!
# Zeroth cohomology with values in a local system

The singular cochains of a space `X` with values in a local system `L`
(`TauCeti.LocalCoefficientSystem.cochainComplex`) assign to every singular simplex an element of
the fibre of `L` at its initial vertex. A `0`-cochain is therefore a family `(c x)` of elements
`c x ∈ L(x)`, one for each point, and on the singular `1`-simplex of a path `γ` from `x` to `y`
its coboundary compares `c y` with the transport of `c x` along `γ`. So a `0`-cocycle is exactly a
**flat section** of `L`: a family with `L(γ) (c x) = c y` for every path `γ` from `x` to `y`
(`TauCeti.LocalCoefficientSystem.map_cohomology₀Eval`). Since there are no coboundaries in
degree zero, the zeroth cohomology is the module of flat sections, that is, the limit of `L` over
the fundamental groupoid:

`H⁰(X; L) ≅ lim L`

(`TauCeti.LocalCoefficientSystem.isLimitCohomology₀Cone`,
`TauCeti.LocalCoefficientSystem.cohomology₀IsoLimit`), with structure maps the values of a class at
the points (`TauCeti.LocalCoefficientSystem.cohomology₀Eval`). This is the dual of the description
of zeroth homology with local coefficients as the colimit of `L`
(`TauCeti.LocalCoefficientSystem.twistedHomology₀IsoColimit`). It holds without choosing base
points, for disconnected `X` as well; on a path-connected space a class is determined by its value
at any one point (`TauCeti.LocalCoefficientSystem.mono_cohomology₀Eval`).

The values at points are natural in the coefficient system
(`TauCeti.LocalCoefficientSystem.cohomologyCoefficientMap_cohomology₀Eval`) and in the space
(`TauCeti.LocalCoefficientSystem.cohomologyPullback_cohomology₀Eval`). Since it only sees the
fundamental groupoid, zeroth cohomology is invariant under pullback along a map that induces an
equivalence of fundamental groupoids
(`TauCeti.LocalCoefficientSystem.isIso_cohomologyPullback_zero`), such as a weak homotopy
equivalence; in positive degrees this needs the whole singular complex.

For the local system `b ↦ H^q(p⁻¹(b); M)` of fibre cohomology of a Serre fibration `p : E → B`
(`TauCeti.TopCat.serreFiberCohomologyLocalSystem`), this describes `H⁰(B; H^q(F; M))`, the
expected column `s = 0` of the second page `E₂^{s,q} = H^s(B; H^q(F; M))` of the cohomological
Serre spectral sequence, as the families of fibre classes that are invariant under transport.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainComplexEval₀`: the value `C⁰(X; L) → L(x)` of a
  `0`-cochain at a point.
* `TauCeti.LocalCoefficientSystem.cohomology₀Eval`: the value `H⁰(X; L) ⟶ L(x)` of a class at a
  point.
* `TauCeti.LocalCoefficientSystem.cohomology₀Cone`: the cone over `L` formed by these values.
* `TauCeti.LocalCoefficientSystem.cohomology₀IsoLimit`: `H⁰(X; L) ≅ lim L`.

## Main results

* `TauCeti.LocalCoefficientSystem.map_cohomology₀Eval`: the values of a class are carried to one
  another by transport along paths.
* `TauCeti.LocalCoefficientSystem.cohomology₀_hom_ext`: a class is determined by its values.
* `TauCeti.LocalCoefficientSystem.isLimitCohomology₀Cone`: zeroth cohomology is the limit of the
  local system.
* `TauCeti.LocalCoefficientSystem.isIso_cohomologyPullback_zero`: zeroth cohomology is invariant
  under maps inducing equivalences of fundamental groupoids, such as weak homotopy equivalences.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits SimplexCategory Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

open TauCeti.TopCat

variable {R : Type u} [Ring R] {X : TopCat.{v}}
  (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- The value of a `0`-cochain at a point `x`: its value on the point simplex at `x`, an element of
the fibre `L(x)`. -/
def cochainComplexEval₀ (x : X) : (cochainComplex L).X 0 →ₗ[R] L.obj (FundamentalGroupoid.mk x) :=
  cochainComplexEval L 0 (TopCat.toSSetObj₀Equiv.symm x)

/-- The value of a `0`-cochain at a point is its value on the point simplex there. -/
lemma cochainComplexEval₀_def (x : X) :
    cochainComplexEval₀ L x = cochainComplexEval L 0 (TopCat.toSSetObj₀Equiv.symm x) := (rfl)

/-- A `0`-cochain is determined by its values at the points. -/
lemma cochainComplex_zero_ext {c d : (cochainComplex L).X 0}
    (h : ∀ x, cochainComplexEval₀ L x c = cochainComplexEval₀ L x d) : c = d := by
  refine cochainComplex_ext L fun σ ↦ ?_
  obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective σ
  exact h x

/-- The value of a `0`-cochain on a singular `0`-simplex with vertex `x`, read in the fibre at
`x`, is its value at `x`. -/
private lemma map_eqToHom_cochainComplexEval_zero (c : (cochainComplex L).X 0)
    (σ : (TopCat.toSSet.obj X) _⦋0⦌) {x : X} (h : initialVertex σ = FundamentalGroupoid.mk x) :
    L.map (eqToHom h) (cochainComplexEval L 0 σ c) = cochainComplexEval₀ L x c := by
  obtain rfl := (Equiv.eq_symm_apply _).2
    (congrArg FundamentalGroupoid.as ((initialVertex_zero σ).symm.trans h))
  rw [eqToHom_map]
  exact eq_of_heq (eqToHom_apply_heq _ _)

/-- **The cocycle condition in degree zero.** A `0`-cochain with vanishing coboundary is a flat
section: its value at the end point of a path is the transport of its value at the start. -/
private lemma map_cochainComplexEval₀_of_d_eq_zero (c : (cochainComplex L).X 0)
    (hc : (cochainComplex L).d 0 1 c = 0) {x y : X} (γ : Path x y) :
    L.map (Path.Homotopic.Quotient.mk γ) (cochainComplexEval₀ L x c) =
      cochainComplexEval₀ L y c := by
  set σ := simplex₁ γ.toContinuousMap
  have h₀ : initialVertex ((TopCat.toSSet.obj X).map (δ 0).op σ) = FundamentalGroupoid.mk y :=
    (initialVertex_zero _).trans (congrArg FundamentalGroupoid.mk
      ((toSSetObj₀Equiv_δ_zero σ).trans ((target₁_simplex₁ γ.toContinuousMap).trans γ.target)))
  have h₁ : initialVertex ((TopCat.toSSet.obj X).map (δ 1).op σ) = FundamentalGroupoid.mk x :=
    (initialVertex_zero _).trans (congrArg FundamentalGroupoid.mk
      ((toSSetObj₀Equiv_δ_one σ).trans ((source₁_simplex₁ γ.toContinuousMap).trans γ.source)))
  -- The coboundary on the singular `1`-simplex of `γ` compares the values at its two faces.
  have hd := congrArg (cochainComplexEval L 1 σ) hc
  rw [cochainComplex_d_eval, Fin.sum_univ_two, map_zero] at hd
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ← sub_eq_add_neg, sub_eq_zero] at hd
  -- Along the simplex, the transport to the vertex `y` is `γ`.
  have he₀ := eqToHom_comp_vertexTransport_δ_zero_simplex₁ γ h₀
  rw [← map_eqToHom_cochainComplexEval_zero L c _ h₀,
    ← map_eqToHom_cochainComplexEval_zero L c _ h₁]
  simpa [vertexTransport_eq_eqToHom (δ 1).op σ (δ_toOrderHom_zero one_ne_zero), ← he₀] using
    congrArg (L.map (vertexTransport (δ 0).op σ ≫ eqToHom h₀)) hd.symm

/-! ### The value of a class at a point -/

/-- The value at a point `x` of a class in zeroth cohomology with values in `L`: the value at the
point simplex at `x` of a cocycle representing it, an element of the fibre `L(x)`. -/
def cohomology₀Eval (x : X) : cohomology L 0 ⟶ L.obj (FundamentalGroupoid.mk x) :=
  (cochainComplex L).isoHomologyπ₀.inv ≫ (cochainComplex L).iCycles 0 ≫
    ModuleCat.ofHom (cochainComplexEval₀ L x)

/-- The value at `x` of the class of a cocycle is the value of the cocycle on the point simplex at
`x`. -/
@[reassoc (attr := simp)]
lemma homologyπ_cohomology₀Eval (x : X) :
    (cochainComplex L).homologyπ 0 ≫ cohomology₀Eval L x =
      (cochainComplex L).iCycles 0 ≫ ModuleCat.ofHom (cochainComplexEval₀ L x) := by
  rw [cohomology₀Eval, ← Category.assoc, ← HomologicalComplex.isoHomologyπ_hom (cochainComplex L)
    _ 0 rfl (by simp), Iso.hom_inv_id, Category.id_comp]

/-- A morphism into zeroth cohomology is determined by the values of its classes at all points. -/
@[ext]
lemma cohomology₀_hom_ext {M : ModuleCat.{max v w} R} {f g : M ⟶ cohomology L 0}
    (h : ∀ x, f ≫ cohomology₀Eval L x = g ≫ cohomology₀Eval L x) : f = g := by
  rw [← cancel_mono (cochainComplex L).isoHomologyπ₀.inv,
    ← cancel_mono ((cochainComplex L).iCycles 0)]
  exact ModuleCat.hom_ext (LinearMap.ext fun m ↦
    cochainComplex_zero_ext L fun x ↦ ConcreteCategory.congr_hom (h x) m)

/-- **Values of a class are flat.** The value of a class in zeroth cohomology at the end point of a
path is the transport of its value at the start. -/
@[reassoc (attr := simp)]
lemma map_cohomology₀Eval {x y : FundamentalGroupoid X} (p : x ⟶ y) :
    cohomology₀Eval L x.as ≫ L.map p = cohomology₀Eval L y.as := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    rw [← cancel_epi ((cochainComplex L).homologyπ 0), homologyπ_cohomology₀Eval_assoc,
      homologyπ_cohomology₀Eval]
    ext z
    exact map_cochainComplexEval₀_of_d_eq_zero L _
      (ConcreteCategory.congr_hom ((cochainComplex L).iCycles_d 0 1) z) γ

/-- The values at the points of a class in zeroth cohomology, as a cone over `L`. -/
-- The cone point must compute to zeroth cohomology in the limit comparison signatures.
@[expose, simps pt π_app]
def cohomology₀Cone : Cone L where
  pt := cohomology L 0
  π :=
    { app x := cohomology₀Eval L x.as
      naturality x y p := by
        rw [Functor.const_obj_map]
        exact (Category.id_comp _).trans (map_cohomology₀Eval L p).symm }

/-- The `0`-cochain whose value on a singular `0`-simplex is the component of a cone over `L` at
its vertex. -/
private def zeroCochainsLift (s : Cone L) : s.pt ⟶ (cochainComplex L).X 0 :=
  ModuleCat.ofHom (LinearMap.pi fun σ ↦ (s.π.app (initialVertex σ)).hom) ≫
    (cochainComplexXIso L 0).inv

private lemma cochainComplexEval_zeroCochainsLift (s : Cone L) (σ : (TopCat.toSSet.obj X) _⦋0⦌)
    (a : s.pt) :
    cochainComplexEval L 0 σ (zeroCochainsLift L s a) = s.π.app (initialVertex σ) a := by
  rw [zeroCochainsLift, ModuleCat.comp_apply, cochainComplexXIso_inv_eval]
  simp

private lemma zeroCochainsLift_d (s : Cone L) :
    zeroCochainsLift L s ≫ (cochainComplex L).d 0 1 = 0 := by
  -- Transport back along a path carries the component of the cone at its end to the one at its
  -- start.
  have hw {j j' : FundamentalGroupoid X} (f : j ⟶ j') (a : s.pt) :
      inv (L.map f) (s.π.app j' a) = s.π.app j a := by
    rw [← Functor.map_inv, ← ConcreteCategory.comp_apply, s.w]
  ext a σ
  -- Both faces carry the value of the cone at the initial vertex of `σ`.
  rw [ModuleCat.comp_apply, cochainComplex_d_eval, Fin.sum_univ_two]
  simp [cochainComplexEval_zeroCochainsLift, hw]

/-- The class of the cocycle `zeroCochainsLift` has the components of the cone as its values. -/
private lemma liftCycles_zeroCochainsLift_cohomology₀Eval (s : Cone L) (x : X) :
    ((cochainComplex L).liftCycles (zeroCochainsLift L s) 1 (by simp) (zeroCochainsLift_d L s) ≫
        (cochainComplex L).isoHomologyπ₀.hom) ≫ cohomology₀Eval L x =
      s.π.app (FundamentalGroupoid.mk x) := by
  rw [Category.assoc, cohomology₀Eval, Iso.hom_inv_id_assoc,
    HomologicalComplex.liftCycles_i_assoc]
  ext a
  exact cochainComplexEval_zeroCochainsLift L s _ a

/-- **Zeroth cohomology with values in a local system is the limit of the local system.** The
structure maps are the values of a class at the points. -/
def isLimitCohomology₀Cone : IsLimit (cohomology₀Cone L) where
  lift s := (cochainComplex L).liftCycles (zeroCochainsLift L s) 1 (by simp)
      (zeroCochainsLift_d L s) ≫ (cochainComplex L).isoHomologyπ₀.hom
  fac s x := liftCycles_zeroCochainsLift_cohomology₀Eval L s x.as
  uniq s f hf := cohomology₀_hom_ext L fun x ↦
    (hf (FundamentalGroupoid.mk x)).trans (liftCycles_zeroCochainsLift_cohomology₀Eval L s x).symm

/-- The canonical identification of zeroth cohomology with values in `L` with the limit of `L`
over the fundamental groupoid. -/
def cohomology₀IsoLimit : cohomology L 0 ≅ limit L :=
  (isLimitCohomology₀Cone L).conePointUniqueUpToIso (limit.isLimit L)

/-- The limit comparison sends a class to the family of its values. -/
@[reassoc (attr := simp)]
lemma cohomology₀IsoLimit_hom_π (x : FundamentalGroupoid X) :
    (cohomology₀IsoLimit L).hom ≫ limit.π L x = cohomology₀Eval L x.as :=
  (isLimitCohomology₀Cone L).conePointUniqueUpToIso_hom_comp (limit.isLimit L) x

/-- The inverse limit comparison sends a compatible family to the class with these values. -/
@[reassoc (attr := simp)]
lemma cohomology₀IsoLimit_inv_cohomology₀Eval (x : FundamentalGroupoid X) :
    (cohomology₀IsoLimit L).inv ≫ cohomology₀Eval L x.as = limit.π L x :=
  (isLimitCohomology₀Cone L).conePointUniqueUpToIso_inv_comp (limit.isLimit L) x

/-! ### Naturality -/

/-- A morphism of local systems acts on the value of a class at a point by its component there. -/
@[reassoc (attr := simp)]
lemma cohomologyCoefficientMap_cohomology₀Eval
    {K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) (x : X) :
    cohomologyCoefficientMap η 0 ≫ cohomology₀Eval K x =
      cohomology₀Eval L x ≫ η.app (FundamentalGroupoid.mk x) := by
  rw [← cancel_epi ((cochainComplex L).homologyπ 0), cohomologyCoefficientMap_eq,
    HomologicalComplex.homologyπ_naturality_assoc, homologyπ_cohomology₀Eval,
    homologyπ_cohomology₀Eval_assoc, HomologicalComplex.cyclesMap_i_assoc]
  congr 1
  ext c
  exact cochainComplexCoefficientMap_eval η 0 c (TopCat.toSSetObj₀Equiv.symm x)

/-- The limit identification is natural in the local system. -/
@[reassoc]
lemma cohomology₀IsoLimit_hom_naturality {K : LocalCoefficientSystem.{u, v, max v w} R X}
    (η : L ⟶ K) :
    cohomologyCoefficientMap η 0 ≫ (cohomology₀IsoLimit K).hom =
      (cohomology₀IsoLimit L).hom ≫ lim.map η := by
  refine limit.hom_ext fun x ↦ ?_
  simp

/-- Pulling a class back along a continuous map `f` and evaluating at `y` gives its value at
`f y`. -/
@[reassoc (attr := simp)]
lemma cohomologyPullback_cohomology₀Eval {Y : TopCat.{v}} (f : Y ⟶ X) (y : Y) :
    cohomologyPullback f L 0 ≫ cohomology₀Eval ((pullback f.hom).obj L) y =
      cohomology₀Eval L (f y) := by
  refine (cancel_epi ((cochainComplex L).homologyπ 0)).1 ?_
  -- The fibre of the pullback at `y` is that of `L` at `f y` only up to unfolding, so the right
  -- side is rewritten through `Eq.trans` rather than `rw`.
  refine Eq.trans ?_ (homologyπ_cohomology₀Eval L (f y)).symm
  rw [cohomologyPullback_eq, HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_cohomology₀Eval, HomologicalComplex.cyclesMap_i_assoc]
  congr 1
  ext c
  exact cochainComplexPullback_eval f L 0 c (TopCat.toSSetObj₀Equiv.symm y)

/-! ### Consequences -/

/-- On a path-connected space a class in zeroth cohomology is determined by its value at any
point. -/
instance mono_cohomology₀Eval [PathConnectedSpace X] (x : X) : Mono (cohomology₀Eval L x) where
  right_cancellation f g h := cohomology₀_hom_ext L fun y ↦ by
    let p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
    rw [← map_cohomology₀Eval L p, reassoc_of% h]

/-- The zeroth cohomology of the empty space vanishes. -/
lemma isZero_cohomology_zero_of_isEmpty [IsEmpty X] : IsZero (cohomology L 0) :=
  (IsZero.iff_id_eq_zero _).2 (cohomology₀_hom_ext L fun x ↦ isEmptyElim x)

/-- **Zeroth cohomology is invariant under equivalences of fundamental groupoids.** If a continuous
map `f : Y ⟶ X` induces an equivalence of fundamental groupoids, as a weak homotopy equivalence
does (`ContinuousMap.IsWeakHomotopyEquivalence.isEquivalence_fundamentalGroupoidMap`), then pulling
back along `f` is an isomorphism `H⁰(X; L) ≅ H⁰(Y; f^* L)`: the flat sections of `L` are the flat
sections of its pullback. -/
theorem isIso_cohomologyPullback_zero {Y : TopCat.{v}} (f : Y ⟶ X)
    [(FundamentalGroupoid.map f.hom).IsEquivalence] : IsIso (cohomologyPullback f L 0) := by
  -- Both sides are limits: `H⁰(Y; f^* L)` of `f^* L`, and `H⁰(X; L)` of `L` read along the
  -- equivalence. Pullback is a morphism between these limit cones.
  let φ : (cohomology₀Cone L).whisker (FundamentalGroupoid.map f.hom) ⟶
      cohomology₀Cone ((pullback f.hom).obj L) :=
    { hom := cohomologyPullback f L 0
      w y := cohomologyPullback_cohomology₀Eval L f y.as }
  have : IsIso φ := ((isLimitCohomology₀Cone L).whiskerEquivalence
    (FundamentalGroupoid.map f.hom).asEquivalence).hom_isIso (isLimitCohomology₀Cone _) φ
  exact (Cone.forget _).map_isIso φ

end TauCeti.LocalCoefficientSystem
