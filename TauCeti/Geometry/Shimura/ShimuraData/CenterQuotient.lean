/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.CenterQuotient
public import TauCeti.Geometry.Shimura.ShimuraData.Torus
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective

/-!
# The adjoint datum of a pure Shimura datum

Let `(G, X)` be a pure Shimura datum. Its adjoint datum `(G^ad, X^ad)` consists of the quotient
`G^ad = G/Z(G)` by the scheme-theoretic center and the full `G^ad(ℝ)`-conjugacy class `X^ad`
containing the composites of the members of `X` with `G → G^ad`. The projection is a morphism of
data `(G, X) → (G^ad, X^ad)`. The map `X → X^ad` need not be surjective, since `G(ℝ) → G^ad(ℝ)`
need not be.

The group `G^ad` is semisimple with trivial center, so it is its own center quotient and the
axioms SV2 and SV3 for the adjoint datum are those for `(G, X)`. Axiom SV1 holds because the
differential of `G → G^ad` is surjective and carries adjoint Hodge components onto adjoint Hodge
components.

A morphism of data whose kernel contains the center factors uniquely through the adjoint datum.
Hence a morphism `(G, X) → (G', X')` whose group homomorphism is surjective induces a morphism of
adjoint data, and this is an isomorphism when the kernel is central. Data related by such a
homomorphism, for instance by a central isogeny, therefore have the same adjoint datum.

## Main declarations

* `TauCeti.Shimura.PureDatum.adjoint`: the adjoint datum.
* `TauCeti.Shimura.PureDatum.toAdjoint`: the projection to the adjoint datum.
* `TauCeti.Shimura.PureDatum.isIso_toAdjoint_iff`: the projection is an isomorphism exactly when
  the group has trivial center.
* `TauCeti.Shimura.PureDatum.toAdjoint_mapRationalPoints_eq_one_iff`: the rational points killed by
  the projection are the central ones. These act trivially on `X`
  (`TauCeti.Shimura.PureDatum.smul_of_isCentralPoint`).
* `TauCeti.Shimura.PureDatum.adjointLift`: the universal property of the projection.
* `TauCeti.Shimura.PureDatum.adjointMap`: functoriality for surjective homomorphisms.
* `TauCeti.Shimura.PureDatum.isIso_adjointMap`: a homomorphism with central kernel induces an
  isomorphism of adjoint data.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §§4–5.
-/

public section

open CategoryTheory

namespace TauCeti.Shimura.PureDatum

noncomputable section

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

variable (D : PureDatum)

/-- The three axioms hold for every member of the class of composites with the projection to the
adjoint group. -/
private theorem adjoint_axioms
    {x : (Fℝ).obj D.G.obj.centerQuotient.obj ⟶ S₀}
    (hx : ShimuraData.ConjugacyClass.ofHom x =
      D.X.map (CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι)) :
    DeligneTorus.HasShimuraAdjointHodgeTypes x ∧
      DeligneTorus.IsCartanInvolutionAtI
        (CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotient.centerQuotientι ≫ x) ∧
      IsNontrivialOnRationalQuotients
        (CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotient.centerQuotientι ≫ x) := by
  obtain ⟨h⟩ := (inferInstance : Nonempty D.Point)
  have := D.G.property.isIso_centerQuotientι_centerQuotient
  -- It suffices to check the axioms on the image of one member of `X`.
  let E := ofHom ⟨D.G.obj.centerQuotient, D.G.property.semisimple_centerQuotient.reductive⟩
    (CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι ≫ h.val)
    ((D.sv1 h).comp_of_injective _ (CommHopfAlgCat.baseChangeMap_injective _
      D.G.obj.faithfullyFlat_centerQuotientι.injective))
    ((DeligneTorus.IsCartanInvolutionAtI.iso_hom_comp_iff
      (e := (Fℝ).mapIso (asIso D.G.obj.centerQuotient.centerQuotientι))).mpr (D.sv2 h))
    ((D.sv3 h).baseChangeMap_comp_of_faithfullyFlat _
      D.G.obj.centerQuotient.faithfullyFlat_centerQuotientι)
  have hX : D.X.map (CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι) = E.X := by
    rw [ofHom_X, ← ShimuraData.ConjugacyClass.map_ofHom,
      ShimuraData.ConjugacyClass.mem_orbit_iff.mp h.property]
  let y : E.Point := ⟨x, ShimuraData.ConjugacyClass.mem_orbit_iff.mpr (hx.trans hX)⟩
  exact ⟨E.sv1 y, E.sv2 y, E.sv3 y⟩

/-- **The adjoint datum** `(G^ad, X^ad)` of a pure Shimura datum `(G, X)`: the quotient of `G` by
its scheme-theoretic center, with the full real conjugacy class of the composites
`S → G_ℝ → G^ad_ℝ`. -/
-- Coordinate morphisms into the adjoint datum have the center quotient as their type.
@[expose, simps G X]
def adjoint : PureDatum where
  G := ⟨D.G.obj.centerQuotient, D.G.property.semisimple_centerQuotient.reductive⟩
  X := D.X.map (CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι)
  sv1 x := by
    exact (adjoint_axioms D (ShimuraData.ConjugacyClass.mem_orbit_iff.mp x.property)).1
  sv2 x := by
    exact (adjoint_axioms D (ShimuraData.ConjugacyClass.mem_orbit_iff.mp x.property)).2.1
  sv3 x := by
    exact (adjoint_axioms D (ShimuraData.ConjugacyClass.mem_orbit_iff.mp x.property)).2.2

/-- The group of the adjoint datum is semisimple. -/
theorem semisimple_adjoint : semisimpleCommHopfAlgProperty ℚ D.adjoint.G.obj :=
  D.G.property.semisimple_centerQuotient

/-- The group of the adjoint datum has trivial scheme-theoretic center. -/
@[simp]
theorem centerDefiningIdeal_adjoint :
    CommHopfAlgCat.centerDefiningIdeal D.adjoint.G.obj.obj =
      HopfIdeal.augmentation ℚ D.adjoint.G.obj.obj :=
  (adjointSemisimpleCommHopfAlgProperty_iff _).mp D.G.property.adjointSemisimple_centerQuotient

/-- The projection from a pure Shimura datum to its adjoint datum. -/
def toAdjoint : D ⟶ D.adjoint where
  comap := D.G.obj.centerQuotientι
  map_X := rfl

/-- The coordinate morphism of the projection is the inclusion of center-coinvariant functions. -/
@[simp]
theorem toAdjoint_comap : D.toAdjoint.comap = D.G.obj.centerQuotientι :=
  (rfl)

/-- A rational point is killed by the projection to the adjoint datum exactly when it is central. -/
@[simp]
theorem toAdjoint_mapRationalPoints_eq_one_iff {γ : D.RationalPoints} :
    D.toAdjoint.mapRationalPoints γ = 1 ↔ HopfAlgebra.IsCentralPoint γ := by
  rw [Hom.mapRationalPoints_apply]
  exact D.G.obj.mapDomain_centerQuotientι_eq_one_iff (A := ℚ)

variable {D} in
/-- **Central rational points act trivially** on the conjugacy class of a datum. -/
theorem smul_of_isCentralPoint {γ : D.RationalPoints} (hγ : HopfAlgebra.IsCentralPoint γ)
    (x : D.Point) : γ • x = x :=
  Subtype.ext ((hγ.pointsBaseChange ℝ).smul_hom x.val)

/-- The projection to the adjoint datum is an epimorphism. -/
instance : Epi D.toAdjoint :=
  epi_of_injective_comap _ D.G.obj.faithfullyFlat_centerQuotientι.injective

/-- The projection to the adjoint datum is an isomorphism exactly when the scheme-theoretic
center of the group is trivial. -/
theorem isIso_toAdjoint_iff :
    IsIso D.toAdjoint ↔ CommHopfAlgCat.centerDefiningIdeal D.G.obj.obj =
      HopfIdeal.augmentation ℚ D.G.obj.obj := by
  rw [isIso_iff_isIso_comap, toAdjoint_comap]
  exact FiniteTypeCommHopfAlgCat.isIso_centerQuotientι_iff

/-- An adjoint datum is its own adjoint datum. -/
instance : IsIso D.adjoint.toAdjoint :=
  D.adjoint.isIso_toAdjoint_iff.mpr D.centerDefiningIdeal_adjoint

variable {D} {E F : PureDatum}

section Lift

variable (f : D ⟶ E)
  (hf : CommHopfAlgCat.kernelHopfIdeal f.comap ≤
    CommHopfAlgCat.centerDefiningIdeal D.G.obj.obj)

/-- A morphism of pure Shimura data whose kernel contains the center factors through the adjoint
datum. Inclusion of subgroups reverses inclusion of Hopf ideals. -/
def adjointLift : D.adjoint ⟶ E where
  comap := FiniteTypeCommHopfAlgCat.liftCenterQuotient f.comap hf
  map_X := by
    refine (ShimuraData.ConjugacyClass.map_comp _ _ D.X).symm.trans (Eq.trans ?_ f.map_X)
    exact congrArg (ShimuraData.ConjugacyClass.map · D.X)
      (((Fℝ).map_comp _ _).symm.trans (congrArg (Fℝ).map
        (FiniteTypeCommHopfAlgCat.liftCenterQuotient_comp_centerQuotientι f.comap hf)))

/-- The coordinate morphism of the factorization is the lift to the center quotient. -/
@[simp]
theorem adjointLift_comap :
    (adjointLift f hf).comap = FiniteTypeCommHopfAlgCat.liftCenterQuotient f.comap hf :=
  (rfl)

/-- The factorization through the adjoint datum recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem toAdjoint_comp_adjointLift : D.toAdjoint ≫ adjointLift f hf = f :=
  hom_ext (FiniteTypeCommHopfAlgCat.liftCenterQuotient_comp_centerQuotientι f.comap hf)

/-- The factorization through the adjoint datum is unique. -/
theorem adjointLift_unique (g : D.adjoint ⟶ E) (hg : D.toAdjoint ≫ g = f) :
    g = adjointLift f hf := by
  rw [← cancel_epi D.toAdjoint, hg, toAdjoint_comp_adjointLift]

end Lift

/-- The kernel of the composite `G → G' → G'^ad` is the preimage of the center of `G'`. -/
theorem kernelHopfIdeal_comp_toAdjoint (f : D ⟶ E) :
    CommHopfAlgCat.kernelHopfIdeal (f ≫ E.toAdjoint).comap =
      (CommHopfAlgCat.centerDefiningIdeal E.G.obj.obj).map f.comap.hom :=
  (CommHopfAlgCat.kernelHopfIdeal_comp E.G.obj.centerQuotientι f.comap).trans
    (congrArg (·.map f.comap.hom)
      (FiniteTypeCommHopfAlgCat.kernelHopfIdeal_centerQuotientι_eq E.G.obj))

/-- The composite of a surjective homomorphism with the projection to the adjoint group kills the
center. -/
theorem kernelHopfIdeal_comp_toAdjoint_le (f : D ⟶ E)
    (hf : Function.Injective f.comap.hom) :
    CommHopfAlgCat.kernelHopfIdeal (f ≫ E.toAdjoint).comap ≤
      CommHopfAlgCat.centerDefiningIdeal D.G.obj.obj := by
  rw [kernelHopfIdeal_comp_toAdjoint]
  exact CommHopfAlgCat.map_centerDefiningIdeal_le f.comap hf

/-- The morphism of adjoint data induced by a morphism of pure Shimura data whose group
homomorphism is surjective. Surjectivity is injectivity of the coordinate morphism; it ensures
that the center maps into the center. -/
def adjointMap (f : D ⟶ E) (hf : Function.Injective f.comap.hom) : D.adjoint ⟶ E.adjoint :=
  adjointLift (f ≫ E.toAdjoint) (kernelHopfIdeal_comp_toAdjoint_le f hf)

/-- The coordinate morphism of the induced morphism is the lift of the composite with the
projection to the adjoint datum. -/
@[simp]
theorem adjointMap_comap (f : D ⟶ E) (hf : Function.Injective f.comap.hom) :
    (adjointMap f hf).comap = FiniteTypeCommHopfAlgCat.liftCenterQuotient
      (f ≫ E.toAdjoint).comap (kernelHopfIdeal_comp_toAdjoint_le f hf) :=
  (rfl)

/-- The induced morphism of adjoint data commutes with the projections. -/
@[reassoc (attr := simp)]
theorem toAdjoint_comp_adjointMap (f : D ⟶ E) (hf : Function.Injective f.comap.hom) :
    D.toAdjoint ≫ adjointMap f hf = f ≫ E.toAdjoint :=
  toAdjoint_comp_adjointLift _ _

/-- The identity induces the identity of the adjoint datum. -/
@[simp]
theorem adjointMap_id :
    adjointMap (𝟙 D) (by rw [id_comap]; exact Function.injective_id) = 𝟙 D.adjoint := by
  rw [← cancel_epi D.toAdjoint, toAdjoint_comp_adjointMap, Category.id_comp, Category.comp_id]

/-- Induced morphisms of adjoint data respect composition. -/
theorem adjointMap_comp (f : D ⟶ E) (g : E ⟶ F) (hf : Function.Injective f.comap.hom)
    (hg : Function.Injective g.comap.hom) :
    adjointMap (f ≫ g) (by rw [comp_comap]; exact hf.comp hg) =
      adjointMap f hf ≫ adjointMap g hg := by
  rw [← cancel_epi D.toAdjoint, toAdjoint_comp_adjointMap, toAdjoint_comp_adjointMap_assoc,
    toAdjoint_comp_adjointMap, Category.assoc]

/-- **Adjoint data are invariant under central quotients.** A morphism of pure Shimura data whose
group homomorphism is surjective with central kernel, for instance a central isogeny, induces an
isomorphism of adjoint data. -/
theorem isIso_adjointMap (f : D ⟶ E) (hf : Function.Injective f.comap.hom)
    (hker : (CommHopfAlgCat.kernelHopfIdeal f.comap).IsCentral) : IsIso (adjointMap f hf) := by
  rw [isIso_iff_isIso_comap]
  apply FiniteTypeCommHopfAlgCat.isIso_liftCenterQuotient_of_faithfullyFlat
  · exact RingHom.FaithfullyFlat.stableUnderComposition _ _
      E.G.obj.faithfullyFlat_centerQuotientι
      ((CommHopfAlgCat.Hom.faithfullyFlat_iff_injective f.comap).mpr hf)
  · rw [kernelHopfIdeal_comp_toAdjoint]
    exact D.G.property.map_centerDefiningIdeal_eq f.comap hf hker

/-- The adjoint datum of a torus datum has trivial group. -/
theorem augmentation_adjoint_ofTorus_eq_bot (T : TorusCommHopfAlgCat ℚ)
    (h : (Fℝ).obj T.obj.obj ⟶ S₀) :
    HopfIdeal.augmentation ℚ (ofTorus T h).adjoint.G.obj.obj = ⊥ := by
  have hG : (ofTorus T h).adjoint.G.obj = T.obj.centerQuotient := by
    simp only [adjoint_G, ofTorus_G]
  rw [hG]
  exact T.obj.augmentation_centerQuotient_eq_bot_of_isCocomm

end

end TauCeti.Shimura.PureDatum
