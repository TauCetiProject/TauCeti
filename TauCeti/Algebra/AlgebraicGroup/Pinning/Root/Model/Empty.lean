/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Bijective
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
public import TauCeti.LinearAlgebra.RootSystem.Empty
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Reductive.Torus
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Pinned groups without roots: the dual group of a torus

Let `k` be a commutative ring with connected spectrum, and let `G` be a pinned reductive group
scheme over `k` with a root model for a based root datum `Ψ` with weight lattice `X`. If `Ψ` has no
roots, then `G` is its maximal torus `D(X)`. Hence its points in a `k`-algebra `R` are the
homomorphisms from `X` to `Rˣ`, and every based action on `Ψ` has exactly one lift to an action on
`G` that preserves the pinning. Conversely a split torus has a pinning, and a root model for every
root datum without roots whose weights are its characters.

This describes the dual group of a torus `T`. Its root datum is the dual of that of `T`, so it has
no roots and the weight lattice `X_*(T)`, and its points are `Hom(X_*(T), Rˣ)`. Uniqueness of the
lift does not need that `k` is a domain of characteristic zero, which
`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.subsingleton` assumes for an arbitrary root datum.

## Main definitions

* `TauCeti.Pinning.ofSplitTorus`: the pinning of a split torus.
* `TauCeti.SplitTorus.pinning`: the pinning of the standard split torus of rank `r`.
* `TauCeti.SplitMaximalTorus.RootModel.ofIsEmpty`: the root model of a split torus.
* `TauCeti.SplitMaximalTorus.RootModel.pointsMulEquivOfIsEmpty`: the points of a pinned group
  without roots.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.ofIsEmpty`: the lift of a based action.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.definingIdeal_eq_bot`: a reductive group scheme with a root
  model for a root datum without roots is its split maximal torus.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.subsingleton_of_isEmpty`: the lift is unique.
* `TauCeti.SplitTorus.nonempty_rootModel`: every based root datum without roots is realized by a
  split torus.

## References

* A. Borel, *Automorphic L-functions*, §§1–2.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ}

/-- **A split torus is its own Borel subgroup**, over every base. -/
theorem SplitMaximalTorus.isBorelOver_bot (T : SplitMaximalTorus k H r)
    (hT : T.definingIdeal = ⊥) : (⊥ : HopfIdeal k H).IsBorelOver k H := by
  have hH := T.reductive_of_definingIdeal_eq_bot hT
  have : Algebra.Smooth k H := hH.smooth
  refine .mk ?_ fun K _ _ _ ↦ ?_
  · let e : H ≃ₐc[k] CommHopfAlgCat.quotient H ⊥ :=
      _root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBotIso H).symm
    exact Algebra.Smooth.of_equiv (A := H) (e : H ≃ₐ[k] CommHopfAlgCat.quotient H ⊥)
  · rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
    have hmax := (T.baseChange K).isMaximalTorus_definingIdeal
    rw [T.definingIdeal_baseChange K, hT, CommHopfAlgCat.baseChangeHopfIdeal_bot] at hmax
    exact (HopfIdeal.isBorelOverAlgClosed_iff ..).mpr
      ⟨inferInstance, HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate hmax.torus,
        fun _ _ _ ↦ bot_le⟩

variable [ConnectedSpace (PrimeSpectrum k)]

namespace Pinning

variable [Algebra.Smooth k H]

/-- **The pinning of a split torus**: the torus is its own Borel subgroup, and there are no simple
roots. -/
def ofSplitTorus (T : SplitMaximalTorus k H r) (hT : T.definingIdeal = ⊥) : Pinning k H r where
  reductive := T.reductive_of_definingIdeal_eq_bot hT
  torus := T
  borel := ⊥
  isBorel := T.isBorelOver_bot hT
  borel_le_torus := bot_le
  rootSpaceEquiv α :=
    have := T.isCocomm_of_definingIdeal_eq_bot hT
    (T.not_isSimpleRoot_of_isCocomm _ _ α.property).elim

@[simp]
theorem ofSplitTorus_torus (T : SplitMaximalTorus k H r) (hT : T.definingIdeal = ⊥) :
    (ofSplitTorus T hT).torus = T := (rfl)

@[simp]
theorem ofSplitTorus_borel (T : SplitMaximalTorus k H r) (hT : T.definingIdeal = ⊥) :
    (ofSplitTorus T hT).borel = ⊥ := (rfl)

/-- The Borel subgroup of a pinned group which is equal to its maximal torus is the whole group. -/
theorem borel_eq_bot {p : Pinning k H r} (hp : p.torus.definingIdeal = ⊥) : p.borel = ⊥ :=
  le_bot_iff.mp (hp ▸ p.borel_le_torus)

/-- A split torus has exactly one pinning with a given parametrization. -/
theorem eq_ofSplitTorus (p : Pinning k H r) (hp : p.torus.definingIdeal = ⊥) :
    p = ofSplitTorus p.torus hp :=
  have := p.torus.isCocomm_of_definingIdeal_eq_bot hp
  ext_rootVector rfl (borel_eq_bot hp) fun _ h ↦
    (p.torus.not_isSimpleRoot_of_isCocomm _ _ h).elim

end Pinning

namespace SplitMaximalTorus.RootModel

section RootModel

variable [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}

/-- The inclusion of the torus is bijective on points if the torus is the whole group. -/
theorem torusPoints_bijective (M : T.RootModel B b) (hT : T.definingIdeal = ⊥) (R : Type*)
    [CommSemiring R] [Algebra k R] : Function.Bijective (M.torusPoints (R := R)) := by
  let e := BialgEquiv.ofBijective T.coordinateMap.hom (T.bijective_coordinateMap_iff.mpr hT)
  refine ⟨M.torusPoints_injective, MonoidHom.range_eq_top.mp ?_⟩
  rw [range_torusPoints, MonoidHom.range_eq_top]
  intro g
  obtain ⟨f, hf⟩ := (e.mapDomainMulEquiv (A := R)).surjective g
  refine ⟨f, ?_⟩
  rw [← hf, BialgEquiv.mapDomainMulEquiv_apply]
  -- Both sides are `f` composed with the coordinate map, since `e` is that map by definition.
  rfl

variable [IsEmpty ι]

/-- **The root model of a split torus** for a root datum without roots: an identification of the
weights with the characters of the torus. -/
def ofIsEmpty (hT : T.definingIdeal = ⊥) (B : HopfIdeal k H) (b : P.Base)
    (e : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)) : T.RootModel B b :=
  have := T.isCocomm_of_definingIdeal_eq_bot hT
  have hT' : Subsingleton (BialgHom.weylGroup T.coordinateMap.hom T.surjective) := by
    rw [BialgHom.weylGroup_eq_bot_of_isCocomm]
    infer_instance
  have : Unique (BialgHom.weylGroup T.coordinateMap.hom T.surjective) := ⟨⟨1⟩, fun _ ↦ hT'.elim _ _⟩
  have hP : Subsingleton P.weylGroup := by
    rw [RootPairing.weylGroup_eq_bot_of_isEmpty]
    infer_instance
  have : Unique P.weylGroup := ⟨⟨1⟩, fun _ ↦ hP.elim _ _⟩
  { characterEquiv := e
    range_root_eq := by
      rw [Set.range_eq_empty, Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm]
    isSimpleRoot_root_iff := isEmptyElim
    weylGroupEquiv := .ofUnique
    weylGroupEquiv_apply w x := by
      obtain rfl := hT'.elim w 1
      rw [map_one, one_smul]
      -- The identity of the Weyl group acts as the identity on characters, by definition.
      rfl }

@[simp]
theorem ofIsEmpty_characterEquiv (hT : T.definingIdeal = ⊥) (B : HopfIdeal k H) (b : P.Base)
    (e : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)) : (ofIsEmpty hT B b e).characterEquiv = e := (rfl)

/-- **A reductive group whose root datum has no roots is its split maximal torus.** -/
theorem definingIdeal_eq_bot (M : T.RootModel B b)
    (hH : reductiveCommHopfAlgPropertyOver k (FiniteTypeCommHopfAlgCat.of k H)) :
    T.definingIdeal = ⊥ :=
  T.definingIdeal_eq_bot_of_nontrivialAdjointWeights_eq_empty hH <| by
    rw [← M.range_root_eq, Set.range_eq_empty]

end RootModel

section Pinning

variable [Algebra.Smooth k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [IsEmpty ι]
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

/-- **The points of a pinned group without roots** are the homomorphisms from the weight lattice `X`
to the units. For the dual group of a torus `T` the weight lattice is `X_*(T)`, so the points of the
dual group in `R` are `Hom(X_*(T), Rˣ)`. -/
def pointsMulEquivOfIsEmpty (R : Type*) [CommSemiring R] [Algebra k R] :
    (Multiplicative X →* Rˣ) ≃* WithConv (H →ₐ[k] R) :=
  .ofBijective M.torusPoints (M.torusPoints_bijective (M.definingIdeal_eq_bot p.reductive) R)

/-- The point of a homomorphism on the weights is its image under the inclusion of the torus. -/
@[simp]
theorem pointsMulEquivOfIsEmpty_apply {R : Type*} [CommSemiring R] [Algebra k R]
    (t : Multiplicative X →* Rˣ) : M.pointsMulEquivOfIsEmpty R t = M.torusPoints t := (rfl)

@[simp]
theorem torusPoints_pointsMulEquivOfIsEmpty_symm {R : Type*} [CommSemiring R] [Algebra k R]
    (g : WithConv (H →ₐ[k] R)) : M.torusPoints ((M.pointsMulEquivOfIsEmpty R).symm g) = g :=
  (M.pointsMulEquivOfIsEmpty R).apply_symm_apply g

variable {Q : Type*} [Monoid Q] (a : Q →* b.basedAut)

/-- **The lift of a based action to a pinned group without roots**: the group is the diagonalizable
group of the weight lattice, and the action is that on the weights. -/
def PinnedAction.ofIsEmpty : M.PinnedAction a where
  coordinate := (p.torus.isoOfDefiningIdealEqBot
    (M.definingIdeal_eq_bot p.reductive)).symm.conjAut.toMonoidHom.comp
      (((M.characterAut.comp b.basedAut.subtype).diagonalizableAction k).comp a)
  pointsAction_torusPoints_universal q := by
    dsimp only
    generalize (MonoidAlgebra.of k (Multiplicative X)).toHomUnits = t
    have hs : ((M.torusPointsMulEquiv t).ofConv.comp (MonoidAlgebra.mapDomainBialgHom k
        (M.characterAut (a q : P.Aut)⁻¹).toMonoidHom : _ →ₐ[k] _)) =
          (M.torusPointsMulEquiv ((P.weightRepresentation b.basedAut.subtype).toMulAut.dualAction
            _ (a q) t)).ofConv := by
      refine MonoidAlgebra.algHom_ext (fun x ↦ ?_) (by ext)
      obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
      simp
    refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
    rw [CommHopfAlgCat.pointsAction_apply_apply, M.torusPoints_apply, M.torusPoints_apply, ← hs,
      AlgHom.comp_apply]
    refine congrArg (M.torusPointsMulEquiv t).ofConv ?_
    have hc : ((((p.torus.isoOfDefiningIdealEqBot
        (M.definingIdeal_eq_bot p.reductive)).symm.conjAut.toMonoidHom.comp
          (((M.characterAut.comp b.basedAut.subtype).diagonalizableAction k).comp a))
            q)⁻¹).asIso.hom ≫ p.torus.coordinateMap = p.torus.coordinateMap ≫
      (((M.characterAut.comp b.basedAut.subtype).diagonalizableAction k (a q))⁻¹).asIso.hom := by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← map_inv,
        Iso.conjAut_apply]
      simp
    refine (DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom hc) h).trans ?_
    rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, ← map_inv,
      MonoidHom.diagonalizableAction_asIso_hom, MonoidHom.comp_apply, Subgroup.subtype_apply,
      InvMemClass.coe_inv]
    -- Both sides are the algebra map of `(a q)⁻¹` on characters at the coordinate map of `h`.
    rfl
  coordinate_mem_borel_iff q f := by
    have h (φ : H ≅ H) : φ.hom.hom f ∈ p.borel ↔ f ∈ p.borel := by
      rw [Pinning.borel_eq_bot (M.definingIdeal_eq_bot p.reductive), HopfIdeal.mem_bot,
        HopfIdeal.mem_bot]
      exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso φ.hom).1
    exact h _
  dualCotangentMap_simpleRootVector _ i := isEmptyElim i.val

variable {M a}

/-- **A based action has at most one lift to a split torus**, over every connected base. -/
instance PinnedAction.subsingleton_of_isEmpty : Subsingleton (M.PinnedAction a) where
  allEq L L' := PinnedAction.ext <| MonoidHom.ext fun q ↦ Aut.ext <| Iso.ext <| by
    have hinj := (p.torus.bijective_coordinateMap_iff.mpr (M.definingIdeal_eq_bot p.reductive)).1
    ext h
    refine hinj ?_
    rw [← BialgHom.comp_apply, ← BialgHom.comp_apply, L.coordinateMap_comp_coordinate,
      L'.coordinateMap_comp_coordinate]

instance PinnedAction.instUniqueOfIsEmpty : Unique (M.PinnedAction a) where
  default := .ofIsEmpty M a
  uniq _ := Subsingleton.elim _ _

end Pinning

end SplitMaximalTorus.RootModel

namespace SplitTorus

variable (k r)

/-- **The pinning of the standard split torus** of rank `r`, over every base with connected
spectrum. -/
def pinning :
    Pinning k (DiagonalizableGroup.coordinateRing k (characterGroup (ULift.{u} (Fin r)))).obj r :=
  .ofSplitTorus (.ofBijective (𝟙 _) Function.bijective_id) <|
    SplitMaximalTorus.definingIdeal_ofBijective ..

/-- The torus of the pinning is the whole group. -/
@[simp]
theorem definingIdeal_torus_pinning : (pinning k r).torus.definingIdeal = ⊥ :=
  SplitMaximalTorus.definingIdeal_ofBijective ..

/-- **Every based root datum without roots is realized by a split torus.** Applied to the dual of
the root datum of a torus, this is the existence of its dual group. -/
theorem nonempty_rootModel {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [IsEmpty ι]
    [Module.Finite ℤ X] {P : RootDatum ι X Y} (b : P.Base) :
    Nonempty ((pinning k (Module.finrank ℤ X)).torus.RootModel (pinning k _).borel b) :=
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : Module.Free ℤ X := inferInstance
  ⟨.ofIsEmpty (definingIdeal_torus_pinning k _) _ b
    ((Module.finBasis ℤ X).reindex Equiv.ulift.symm).repr⟩

end SplitTorus

end TauCeti
