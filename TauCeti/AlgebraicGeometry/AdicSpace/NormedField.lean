/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.CompleteAffinoidOpen
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.Pair.PowerBounded
public import TauCeti.RingTheory.Huber.Restricted.Noetherian

/-!
# The affinoid adic space of a complete ultrametric field

The closed unit ball of a complete nontrivially normed ultrametric field `K` is the
power-bounded subring. Strong noetherianness makes this pair sheafy, so
`AdicSpace.ofNormedField K` presents the affinoid adic space `Spa(K, K°)` without an explicit
pair of definition. Its morphisms can be computed using `AdicSpace.ofPairHomEquiv`.

`Spa(K, K°)` has exactly one point. A continuous ring map `f : L →+* Ω` of such fields induces
`AdicSpace.comapOfNormedField f : Spa(Ω, Ω°) ⟶ Spa(L, L°)`, contravariantly functorial in `f`
(`AdicSpace.comapOfNormedField_id`, `AdicSpace.comapOfNormedField_comp`,
`AdicSpace.comapOfNormedField_comp_comapOfNormedField`).
For a Huber pair `S = (K, K⁺)` on such a field,
`AdicSpace.fieldPairRestriction S : Spa(K, K°) ⟶ Spa(K, K⁺)` is induced by the identity of `K`.
For maps of Huber field pairs,
`fieldPairRestriction_naturality` relates the induced map to the one on maximal pairs.
`fieldPairRestriction_eq_comapOfPair` identifies restriction with the map of affinoids.
The whole space
`AdicSpace.normedFieldCompleteAffinoidOpen K` is a complete affinoid open of `Spa(K, K°)`, and on
these charts the map of affinoid opens induced by `f` is `AdicSpace.comapOfNormedField f`.
-/

public section

namespace TauCeti.AdicSpace

open _root_.CategoryTheory Huber

/-- The affinoid adic space `Spa(K, K°)` of a complete nontrivially normed ultrametric field, with
the closed unit ball as its ring of integral elements. -/
noncomputable abbrev ofNormedField (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : AdicSpace :=
  ofPair (Pair.powerBounded K)
    (isSheafyForEveryPresentation_of_isStronglyNoetherian
      (Pair.powerBounded K).isRingOfIntegralElements)

universe u

variable {L Ω E : Type u}
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]

/-- The restriction from `Spa(L, L°)` to the spectrum of a Huber pair on the same field. -/
noncomputable def fieldPairRestriction (S : Pair L) :
    ofNormedField L ⟶
      ofPair S (isSheafyForEveryPresentation_of_isStronglyNoetherian S.isRingOfIntegralElements) :=
  comapOfPair _ _ S.toPowerBounded

/-- Restriction is induced by the canonical map to the power-bounded pair. -/
theorem fieldPairRestriction_eq_comapOfPair (S : Pair L) :
    fieldPairRestriction S = comapOfPair
      (isSheafyForEveryPresentation_of_isStronglyNoetherian S.isRingOfIntegralElements)
      (isSheafyForEveryPresentation_of_isStronglyNoetherian
        (Pair.powerBounded L).isRingOfIntegralElements) S.toPowerBounded := (rfl)

/-- Restricting the maximal pair leaves its spectrum unchanged. -/
@[simp]
theorem fieldPairRestriction_powerBounded :
    fieldPairRestriction (Pair.powerBounded L) = 𝟙 _ := by
  simp [fieldPairRestriction]

/-- The ring map of the restriction is the identity on the field. -/
@[simp]
theorem ofPairHomEquiv_fieldPairRestriction (S : Pair L) :
    (ofPairHomEquiv _ _ (fieldPairRestriction S)).toRingHom = RingHom.id L := by
  simp [fieldPairRestriction]

/-- A map between adic spectra of fields detects equality of maps to a field spectrum. -/
theorem ofNormedField_comp_right_inj (v : ofNormedField Ω ⟶ ofNormedField E)
    {f g : ofNormedField E ⟶ ofNormedField L} : v ≫ f = v ≫ g ↔ f = g := by
  exact ofPair_comp_right_inj v (ofPairHomEquiv _ _ v).toRingHom.injective

/-- `Spa(L, L°)` has exactly one point, since its points are the points of
`spa (powerBoundedSubring L)`. -/
noncomputable instance (L : Type u) [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] : Unique (ofNormedField L).obj :=
  have : Unique (ValuationSpectrum.spa (Pair.powerBounded L).plus) := by
    rw [Pair.powerBounded_plus]
    infer_instance
  (ofPairHomeomorph _ _).toEquiv.unique

/-- The morphism `Spa(Ω, Ω°) ⟶ Spa(L, L°)` induced contravariantly by a continuous ring map
`f : L →+* Ω`. -/
noncomputable def comapOfNormedField (f : L →+* Ω) (hf : Continuous f) :
    ofNormedField Ω ⟶ ofNormedField L :=
  comapOfPair _ _ (Pair.powerBoundedHom f hf)

/-- For a morphism of Huber pairs on complete nontrivially normed ultrametric fields,
restriction from the maximal pairs commutes with the induced maps of spectra. -/
@[reassoc]
theorem fieldPairRestriction_naturality {S : Pair L} {T : Pair Ω} (φ : Pair.Hom S T) :
    fieldPairRestriction T ≫ comapOfPair _ _ φ =
      comapOfNormedField φ.toRingHom φ.continuous_toRingHom ≫ fieldPairRestriction S := by
  rw [fieldPairRestriction_eq_comapOfPair, fieldPairRestriction_eq_comapOfPair]
  unfold comapOfNormedField
  rw [← comapOfPair_comp, ← comapOfPair_comp, φ.toPowerBounded_naturality]

/-- The ring map underlying `comapOfNormedField f` is `f`. -/
@[simp]
theorem ofPairHomEquiv_comapOfNormedField (f : L →+* Ω) (hf : Continuous f) :
    (ofPairHomEquiv _ _ (comapOfNormedField f hf)).toRingHom = f := by
  simp [comapOfNormedField]

/-- The identity of `L` induces the identity of `Spa(L, L°)`. -/
@[simp]
theorem comapOfNormedField_id : comapOfNormedField (RingHom.id L) continuous_id = 𝟙 _ :=
  (congrArg (comapOfPair _ _) (Pair.Hom.ext (by simp))).trans (comapOfPair_id _ _)

/-- `comapOfNormedField` is contravariant: if `k = g ∘ f`, then the morphism induced by `k` is the
composite of those induced by `g` and by `f`. The composite is given as a separate map `k` so
that the lemma applies to maps that agree with `g.comp f` only pointwise, such as inclusions of
intermediate fields. -/
theorem comapOfNormedField_comp (f : L →+* E) (g : E →+* Ω) (k : L →+* Ω) (hf : Continuous f)
    (hg : Continuous g) (hk : Continuous k) (h : ∀ x, k x = g (f x)) :
    comapOfNormedField k hk = comapOfNormedField g hg ≫ comapOfNormedField f hf :=
  (congrArg (comapOfPair _ _) (Pair.Hom.ext (RingHom.ext (by simpa using h)))).trans
    (comapOfPair_comp _ _ _ (Pair.powerBoundedHom f hf) (Pair.powerBoundedHom g hg))

/-- The composite of the morphisms induced by `g` and by `f` is induced by `g.comp f`. -/
@[reassoc (attr := simp)]
theorem comapOfNormedField_comp_comapOfNormedField (f : L →+* E) (g : E →+* Ω)
    (hf : Continuous f) (hg : Continuous g) :
    comapOfNormedField g hg ≫ comapOfNormedField f hf =
      comapOfNormedField (g.comp f) (hg.comp hf) :=
  (comapOfNormedField_comp f g _ hf hg _ fun _ ↦ rfl).symm

/-- The whole of `Spa(L, L°)`, as a complete affinoid open of itself, with ring `L`. -/
noncomputable abbrev normedFieldCompleteAffinoidOpen (L : Type u) [NontriviallyNormedField L]
    [IsUltrametricDist L] [CompleteSpace L] :
    PreAdicSpace.CompleteAffinoidOpen (ofNormedField L).obj :=
  ofPairCompleteAffinoidOpen _ _

/-- On whole charts, the map of complete affinoid opens induced by a continuous ring map `f` is
`comapOfNormedField f`. -/
@[reassoc]
theorem pairComap_normedFieldCompleteAffinoidOpen_comp_hom (f : L →+* Ω) (hf : Continuous f) :
    (normedFieldCompleteAffinoidOpen L).pairComap (normedFieldCompleteAffinoidOpen Ω)
        (Pair.powerBoundedHom f hf) ≫ (normedFieldCompleteAffinoidOpen L).hom =
      (normedFieldCompleteAffinoidOpen Ω).hom ≫ (comapOfNormedField f hf).hom :=
  pairComap_ofPairCompleteAffinoidOpen_comp_hom _ _ (Pair.powerBoundedHom f hf)

end TauCeti.AdicSpace
