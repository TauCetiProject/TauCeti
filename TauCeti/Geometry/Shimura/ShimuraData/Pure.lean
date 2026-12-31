/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Geometry.Shimura.ShimuraData.AdjointHodge
public import TauCeti.Geometry.Shimura.ShimuraData.ConjugacyClass
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage

/-!
# Pure Shimura data

A pure Shimura datum consists of a connected reductive rational group and a full real
conjugacy class of algebraic homomorphisms from the Deligne torus satisfying SV1–SV3.
We use the represented quotient by the scheme-theoretic center to test the Cartan and
rational nontriviality conditions. Morphisms are rational group homomorphisms preserving
the marked conjugacy class, and their maps on points are given by composition. The rational points
of the group act on the conjugacy class by conjugation through `G(ℚ) → G(ℝ)`, and the central ones
act trivially.

See J. S. Milne, *Introduction to Shimura Varieties*, Definitions 5.5 and 5.15.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.Shimura

noncomputable section

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S

variable {A : CommHopfAlgCat.{0} ℚ}

/-- The conjugation action on homomorphisms into a real scalar extension. This instance lets
instance search find the existing action when the point type reduces to a tensor product. It is
scoped to `TauCeti.Shimura`, where statements about conjugates of such homomorphisms use it. -/
scoped instance instMulActionBaseChangeHom {B : CommHopfAlgCat ℝ} :
    MulAction (WithConv (CommHopfAlgCat.baseChange (K := ℝ) A →ₐ[ℝ] ℝ))
      (CommHopfAlgCat.baseChange (K := ℝ) A ⟶ B) :=
  CommHopfAlgCat.instMulActionHom (H := CommHopfAlgCat.baseChange (K := ℝ) A) (L := B)

/-- The rational nontriviality condition for a map from the Deligne torus to the real extension
of a rational group. A map must remain nontrivial on every nontrivial rational algebraic
quotient. For an adjoint semisimple group this is SV3, since its rational quotients are products
of subsets of its rational simple factors. Faithful flatness encodes the quotient projection
and a nonzero augmentation ideal encodes a nontrivial quotient. -/
@[mk_iff]
structure IsNontrivialOnRationalQuotients
    (h : CommHopfAlgCat.baseChange (K := ℝ) A ⟶ S₀) : Prop where
  /-- The composite with a nontrivial rational quotient is nontrivial. -/
  comp_ne ⦃Q : FiniteTypeCommHopfAlgCat.{0, 0} ℚ⦄ (f : Q.obj ⟶ A) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat →
    HopfIdeal.augmentation ℚ Q.obj ≠ ⊥ →
    CommHopfAlgCat.baseChangeMap f ≫ h ≠
      CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℝ S₀).comp
        (Bialgebra.counitBialgHom ℝ (CommHopfAlgCat.baseChange (K := ℝ) Q.obj)))

/-- The rational nontriviality condition is invariant under real conjugation. -/
@[simp]
theorem IsNontrivialOnRationalQuotients.innerConjugationIso_iff
    (g : HopfAlgebra.points (H := CommHopfAlgCat.baseChange (K := ℝ) A) (CommAlgCat.of ℝ ℝ))
    (h : CommHopfAlgCat.baseChange (K := ℝ) A ⟶ S₀) :
    IsNontrivialOnRationalQuotients
      (((CommHopfAlgCat.baseChange (K := ℝ) A).innerConjugationIso g).hom ≫ h) ↔
      IsNontrivialOnRationalQuotients h := by
  rw [← CommHopfAlgCat.smul_hom_def g h]
  simp only [isNontrivialOnRationalQuotients_iff]
  refine forall_congr' fun Q ↦ forall_congr' fun f ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  rw [CommHopfAlgCat.Hom.comp_smul]
  let p : HopfAlgebra.points (H := CommHopfAlgCat.baseChange (K := ℝ) Q.obj)
      (CommAlgCat.of ℝ ℝ) := BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap f).hom g
  let t : CommHopfAlgCat.baseChange (K := ℝ) Q.obj ⟶ S₀ :=
    CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℝ S₀).comp
      (Bialgebra.counitBialgHom ℝ (CommHopfAlgCat.baseChange (K := ℝ) Q.obj)))
  have ht : p • t = t := CommHopfAlgCat.smul_hom_unit_comp_counit p
  simpa only [ht] using ((MulAction.injective p).ne_iff :
    p • (CommHopfAlgCat.baseChangeMap f ≫ h) ≠ p • t ↔ _)

/-- The rational nontriviality condition passes to rational quotients of the target: a quotient of
the quotient is a quotient of the original group. -/
theorem IsNontrivialOnRationalQuotients.baseChangeMap_comp_of_faithfullyFlat
    {B : CommHopfAlgCat.{0} ℚ} {h : CommHopfAlgCat.baseChange (K := ℝ) A ⟶ S₀}
    (hh : IsNontrivialOnRationalQuotients h) (f : B ⟶ A)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    IsNontrivialOnRationalQuotients (CommHopfAlgCat.baseChangeMap f ≫ h) := by
  constructor
  intro Q g hg hQ
  rw [← CommHopfAlgCat.baseChangeFunctor_map, ← CommHopfAlgCat.baseChangeFunctor_map,
    ← Functor.map_comp_assoc]
  exact hh.comp_ne (g ≫ f)
    (RingHom.FaithfullyFlat.stableUnderComposition _ _ hg hf) hQ

/-- The rational nontriviality condition is invariant under isomorphisms of the rational group. -/
@[simp]
theorem IsNontrivialOnRationalQuotients.baseChangeMap_iso_hom_comp_iff {B : CommHopfAlgCat ℚ}
    (e : B ≅ A) {h : CommHopfAlgCat.baseChange (K := ℝ) A ⟶ S₀} :
    IsNontrivialOnRationalQuotients (CommHopfAlgCat.baseChangeMap e.hom ≫ h) ↔
      IsNontrivialOnRationalQuotients h := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ hh.baseChangeMap_comp_of_faithfullyFlat e.hom
    (.of_bijective (ConcreteCategory.bijective_of_isIso e.hom))⟩
  have h' := hh.baseChangeMap_comp_of_faithfullyFlat e.inv
    (.of_bijective (ConcreteCategory.bijective_of_isIso e.inv))
  rwa [← CommHopfAlgCat.baseChangeFunctor_map, ← CommHopfAlgCat.baseChangeFunctor_map,
    Iso.inv_hom_id_map_assoc] at h'

/-- SV3 holds for a map to a trivial rational group, which has no nontrivial quotients. -/
theorem IsNontrivialOnRationalQuotients.of_augmentation_eq_bot
    {h : CommHopfAlgCat.baseChange (K := ℝ) A ⟶ S₀}
    (hA : HopfIdeal.augmentation ℚ A = ⊥) : IsNontrivialOnRationalQuotients h := by
  constructor
  intro Q f hf hQ
  exfalso
  apply hQ
  have hker : CommHopfAlgCat.kernelHopfIdeal f = ⊥ :=
    bot_unique (hA ▸ HopfIdeal.le_augmentation ℚ A (CommHopfAlgCat.kernelHopfIdeal f))
  exact CommHopfAlgCat.augmentation_eq_bot_of_kernelHopfIdeal_eq_bot f hf hker

/-- The rational nontriviality condition holds as soon as every rational homomorphism which becomes
trivial after composition with `h` is trivial. -/
theorem IsNontrivialOnRationalQuotients.of_forall_eq_unit_comp_counit
    {h : CommHopfAlgCat.baseChange (K := ℝ) A ⟶ S₀}
    (H : ∀ ⦃Q : FiniteTypeCommHopfAlgCat.{0, 0} ℚ⦄ (f : Q.obj ⟶ A),
      CommHopfAlgCat.baseChangeMap f ≫ h =
        CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℝ S₀).comp
          (Bialgebra.counitBialgHom ℝ (CommHopfAlgCat.baseChange (K := ℝ) Q.obj))) →
      f = CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℚ A).comp
        (Bialgebra.counitBialgHom ℚ Q.obj))) :
    IsNontrivialOnRationalQuotients h := by
  refine ⟨fun Q f hf hQ hfh ↦ hQ ((eq_bot_iff).2 fun x hx ↦ hf.injective ?_)⟩
  have hx₀ : Coalgebra.counit (R := ℚ) x = 0 := (HopfIdeal.mem_augmentation ..).1 hx
  have hfx := congrArg (fun φ ↦ φ.hom x) (H f hfh)
  simp only [CommHopfAlgCat.hom_ofHom, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply, hx₀,
    map_zero] at hfx
  exact hfx.trans (map_zero _).symm

/-- A pure Shimura datum in Hopf coordinates. The quotient by the full scheme-theoretic
center is determined by the rational reductive group. Axioms SV2 and SV3 refer to the
Deligne torus map projected to this quotient. -/
structure PureDatum where
  /-- The coordinate Hopf algebra of the rational reductive group. -/
  G : ReductiveCommHopfAlgCat.{0} ℚ
  /-- The full real conjugacy class of Deligne torus homomorphisms. -/
  X : ShimuraData.ConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) G.obj.obj)
  /-- SV1 is the adjoint Hodge type condition. -/
  sv1 (h : X.orbit) : DeligneTorus.HasShimuraAdjointHodgeTypes h.val
  /-- SV2 is the Cartan condition on the adjoint group. -/
  sv2 (h : X.orbit) : DeligneTorus.IsCartanInvolutionAtI
    (CommHopfAlgCat.baseChangeMap G.obj.centerQuotientι ≫ h.val)
  /-- SV3 excludes a trivial projection to a rational simple adjoint factor. -/
  sv3 (h : X.orbit) : IsNontrivialOnRationalQuotients
    (CommHopfAlgCat.baseChangeMap G.obj.centerQuotientι ≫ h.val)

namespace PureDatum

/-- The actual algebraic homomorphisms in the class of a pure Shimura datum. -/
abbrev Point (D : PureDatum) := D.X.orbit

/-- A full conjugacy class always contains a representative. -/
instance (D : PureDatum) : Nonempty D.Point :=
  D.X.nonempty_orbit.to_subtype

/-- To construct a datum from a Deligne torus homomorphism, it suffices to check the three
Shimura axioms on that representative. -/
-- The output class lies over the input group, so expose the constructor for this dependent
-- definitional equality. The projection lemmas give its formulas to the simplifier.
@[expose, simps G X]
def ofHom (G : ReductiveCommHopfAlgCat.{0} ℚ)
    (h : CommHopfAlgCat.baseChange (K := ℝ) G.obj.obj ⟶ S₀)
    (h₁ : DeligneTorus.HasShimuraAdjointHodgeTypes h)
    (h₂ : DeligneTorus.IsCartanInvolutionAtI
      (CommHopfAlgCat.baseChangeMap G.obj.centerQuotientι ≫ h))
    (h₃ : IsNontrivialOnRationalQuotients
      (CommHopfAlgCat.baseChangeMap G.obj.centerQuotientι ≫ h)) : PureDatum := by
  let X := ShimuraData.ConjugacyClass.ofHom h
  have axioms (x : X.orbit) :
      DeligneTorus.HasShimuraAdjointHodgeTypes x.val ∧
      DeligneTorus.IsCartanInvolutionAtI
        (CommHopfAlgCat.baseChangeMap G.obj.centerQuotientι ≫ x.val) ∧
      IsNontrivialOnRationalQuotients
        (CommHopfAlgCat.baseChangeMap G.obj.centerQuotientι ≫ x.val) := by
    have hx := (Set.ext_iff.mp (ShimuraData.ConjugacyClass.orbit_ofHom h) x.val).mp x.property
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hx
    rw [← hg, CommHopfAlgCat.Hom.comp_smul]
    exact ⟨(DeligneTorus.HasShimuraAdjointHodgeTypes.innerConjugationIso_iff g).mpr h₁,
      DeligneTorus.IsCartanInvolutionAtI.innerConjugationIso_iff.mpr h₂,
      (IsNontrivialOnRationalQuotients.innerConjugationIso_iff _ _).mpr h₃⟩
  exact ⟨G, X, fun x ↦ (axioms x).1, fun x ↦ (axioms x).2.1, fun x ↦ (axioms x).2.2⟩

section

variable (G : ReductiveCommHopfAlgCat.{0} ℚ)
  (h : CommHopfAlgCat.baseChange (K := ℝ) G.obj.obj ⟶ S₀)
  (h₁ : DeligneTorus.HasShimuraAdjointHodgeTypes h)
  (h₂ : DeligneTorus.IsCartanInvolutionAtI
    (CommHopfAlgCat.baseChangeMap G.obj.centerQuotientι ≫ h))
  (h₃ : IsNontrivialOnRationalQuotients
    (CommHopfAlgCat.baseChangeMap G.obj.centerQuotientι ≫ h))

/-- The representative used to construct a pure Shimura datum is a point of that datum. -/
def ofHom.point : (ofHom G h h₁ h₂ h₃).Point :=
  ⟨h, ShimuraData.ConjugacyClass.mem_orbit_iff.mpr (ofHom_X G h h₁ h₂ h₃).symm⟩

/-- The defining point has the given Deligne torus homomorphism as its value. -/
@[simp]
theorem ofHom.coe_point : (ofHom.point G h h₁ h₂ h₃).val = h :=
  (rfl)

end

local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

/-- A morphism of pure Shimura data is a rational homomorphism carrying the marked source
class into the marked target class. Coordinate morphisms run in the opposite direction. -/
@[ext]
structure Hom (D E : PureDatum) where
  /-- The comorphism of the rational group homomorphism. -/
  comap : E.G.obj.obj ⟶ D.G.obj.obj
  /-- The full target class generated by the composites is the marked class. -/
  map_X : D.X.map ((Fℝ).map comap) = E.X

instance : Category PureDatum where
  Hom := Hom
  id D := ⟨𝟙 _, by rw [(Fℝ).map_id, ShimuraData.ConjugacyClass.map_id]⟩
  comp f g := ⟨g.comap ≫ f.comap, by
    rw [(Fℝ).map_comp, ShimuraData.ConjugacyClass.map_comp, f.map_X, g.map_X]⟩
  id_comp f := Hom.ext (Category.comp_id _)
  comp_id f := Hom.ext (Category.id_comp _)
  assoc f g h := Hom.ext (Category.assoc _ _ _).symm

variable {D E F : PureDatum}

/-- Two morphisms of pure Shimura data agree if their coordinate morphisms agree. -/
@[ext]
theorem hom_ext {f g : D ⟶ E} (h : f.comap = g.comap) : f = g :=
  Hom.ext h

/-- The coordinate morphism of the identity datum morphism. -/
@[simp]
theorem id_comap (D : PureDatum) : (𝟙 D : D ⟶ D).comap = 𝟙 _ :=
  (rfl)

/-- The coordinate morphism of a composite composes in reverse order. -/
@[simp]
theorem comp_comap (f : D ⟶ E) (g : E ⟶ F) : (f ≫ g).comap = g.comap ≫ f.comap :=
  (rfl)

/-- A morphism of pure Shimura data with injective coordinate morphism is an epimorphism. -/
theorem epi_of_injective_comap (f : D ⟶ E)
    (hf : Function.Injective f.comap.hom) : Epi f where
  left_cancellation g h he := by
    have := ConcreteCategory.mono_of_injective f.comap hf
    apply hom_ext
    rw [← cancel_mono f.comap, ← comp_comap, ← comp_comap, he]

/-- A morphism of pure Shimura data is an isomorphism exactly when its coordinate morphism is:
the inverse group homomorphism automatically preserves the marked classes. -/
theorem isIso_iff_isIso_comap (f : D ⟶ E) : IsIso f ↔ IsIso f.comap := by
  constructor
  · intro
    exact ⟨(inv f).comap, by rw [← comp_comap, IsIso.inv_hom_id, id_comap],
      by rw [← comp_comap, IsIso.hom_inv_id, id_comap]⟩
  · intro
    let g : E ⟶ D := ⟨inv f.comap, by
      rw [← f.map_X, ← ShimuraData.ConjugacyClass.map_comp, ← (Fℝ).map_comp, IsIso.inv_hom_id,
        (Fℝ).map_id, ShimuraData.ConjugacyClass.map_id]⟩
    exact ⟨g, hom_ext (IsIso.inv_hom_id f.comap), hom_ext (IsIso.hom_inv_id f.comap)⟩

/-- A datum morphism acts on actual members of the marked conjugacy classes. -/
def Hom.mapPoint (f : D ⟶ E) : D.Point → E.Point :=
  fun h ↦ ⟨(Fℝ).map f.comap ≫ h.val,
    (ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit ((Fℝ).map f.comap) h).mp f.map_X⟩

/-- The map on points is composition with the real extension of the rational homomorphism. -/
@[simp]
theorem Hom.coe_mapPoint (f : D ⟶ E) (h : D.Point) :
    (f.mapPoint h).val = (Fℝ).map f.comap ≫ h.val :=
  (rfl)

/-- The identity datum morphism fixes each point. -/
@[simp]
theorem id_mapPoint (h : D.Point) : Hom.mapPoint (𝟙 D) h = h := by
  apply Subtype.ext
  rw [Hom.coe_mapPoint, id_comap, (Fℝ).map_id, Category.id_comp]

/-- The map on points respects composition of datum morphisms. -/
@[simp]
theorem comp_mapPoint (f : D ⟶ E) (g : E ⟶ F) (h : D.Point) :
    Hom.mapPoint (f ≫ g) h = g.mapPoint (f.mapPoint h) := by
  apply Subtype.ext
  rw [Hom.coe_mapPoint, Hom.coe_mapPoint, Hom.coe_mapPoint, comp_comap,
    (Fℝ).map_comp, Category.assoc]

/-- The map `X → X'` induced by a morphism of data is equivariant for the map on real points. -/
theorem Hom.mapPoint_real_smul (f : D ⟶ E)
    (g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ)) (h : D.Point) :
    f.mapPoint (g • h) =
      BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap f.comap).hom g • f.mapPoint h := by
  apply Subtype.ext
  rw [Hom.coe_mapPoint, CommHopfAlgCat.baseChangeFunctor_map]
  simp only [Hom.coe_mapPoint, MulAction.orbitRel.Quotient.orbit.coe_smul]
  exact CommHopfAlgCat.Hom.comp_smul _ g h.val

/-- The group `G(ℚ)` of rational points of a pure Shimura datum `(G, X)`. -/
abbrev RationalPoints (D : PureDatum) : Type := WithConv (D.G.obj.obj →ₐ[ℚ] ℚ)

/-- The rational points act on the conjugacy class by conjugation through `G(ℚ) → G(ℝ)`. -/
instance : MulAction D.RationalPoints D.Point :=
  MulAction.compHom _ (AlgHom.pointsBaseChange (A := D.G.obj.obj) ℝ)

/-- A rational point acts through its image in the real points. -/
theorem rational_smul_def (γ : D.RationalPoints) (x : D.Point) :
    γ • x = AlgHom.pointsBaseChange (A := D.G.obj.obj) ℝ γ • x :=
  (rfl)

/-- **Central rational points act trivially** on the conjugacy class of a datum. -/
theorem smul_of_isCentralPoint {γ : D.RationalPoints} (hγ : HopfAlgebra.IsCentralPoint γ)
    (x : D.Point) : γ • x = x := by
  apply Subtype.ext
  rw [rational_smul_def, MulAction.orbitRel.Quotient.orbit.coe_smul]
  exact (hγ.pointsBaseChange ℝ).smul_hom x.val

/-- The homomorphism `G(ℚ) → G'(ℚ)` induced by a morphism `(G, X) ⟶ (G', X')` of pure Shimura
data. -/
def Hom.mapRationalPoints (f : D ⟶ E) : D.RationalPoints →* E.RationalPoints :=
  BialgHom.mapDomain f.comap.hom

/-- The map on rational points is composition with the coordinate morphism. -/
theorem Hom.mapRationalPoints_apply (f : D ⟶ E) (q : D.RationalPoints) :
    f.mapRationalPoints q = BialgHom.mapDomain f.comap.hom q :=
  (rfl)

/-- The identity morphism of a datum induces the identity on rational points. -/
@[simp]
theorem id_mapRationalPoints (q : D.RationalPoints) : Hom.mapRationalPoints (𝟙 D) q = q := by
  simp only [Hom.mapRationalPoints_apply, id_comap, CommHopfAlgCat.hom_id_eq_bialgHom_id,
    BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- The map on rational points respects composition of morphisms of data. -/
@[simp]
theorem comp_mapRationalPoints (f : D ⟶ E) (g : E ⟶ F) (q : D.RationalPoints) :
    Hom.mapRationalPoints (f ≫ g) q = g.mapRationalPoints (f.mapRationalPoints q) := by
  simp only [Hom.mapRationalPoints_apply, comp_comap, CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The map `X → X'` induced by a morphism of data is equivariant for the map on rational points. -/
@[simp]
theorem Hom.mapPoint_smul (f : D ⟶ E) (q : D.RationalPoints) (x : D.Point) :
    f.mapPoint (q • x) = f.mapRationalPoints q • f.mapPoint x := by
  rw [rational_smul_def, rational_smul_def, mapPoint_real_smul, mapRationalPoints_apply,
    ← BialgHom.mapDomain_pointsBaseChange, CommHopfAlgCat.hom_baseChangeMap]

end PureDatum

end

end TauCeti.Shimura
