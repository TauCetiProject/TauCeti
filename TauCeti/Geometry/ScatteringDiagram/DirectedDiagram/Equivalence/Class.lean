/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Equivalence.Functoriality

/-!
# Equivalence classes of directed scattering diagrams

The type `DirectedDiagram.EquivalenceClass h H` consists of the directed diagrams for the wall
spaces `H` modulo equivalence at every order, and `DirectedDiagram.LevelEquivalenceClass h H k` of
those diagrams modulo equivalence at order `k`. A diagram is equivalent to one indexed by a
countable type in the lowest universe (`DirectedDiagram.exists_countable_refinement`), so the
classes are formed from diagrams of that kind alone. Every directed diagram, whatever the universe
of its index type, still has a class, and two diagrams have the same class exactly when they are
equivalent (`DirectedDiagram.equivalenceClass_eq_iff`,
`DirectedDiagram.levelEquivalenceClass_eq_iff`).

A class is determined by its order-`k` classes (`DirectedDiagram.EquivalenceClass.ext`).
Consistency, fixed-degree coefficient maps and compatible affine coordinate changes descend to
classes, and the order-`k` class of an image under a coordinate change is computed at any source
order covering the cutoff modulus of `k`.
-/

public section

noncomputable section

namespace TauCeti.DirectedDiagram

variable {Γ Λ R V L ι κ : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V}

section Definitions

variable (h : Toric.IsIntegralLattice i) (H : DirectedWallSpaces ρ ℒ)

private def equivalentSetoid : Setoid (Σ κ : Type, DirectedDiagram (d := d) h H κ) where
  r D E := D.snd.Equivalent E.snd
  iseqv := ⟨fun D => .refl D.snd, .symm, .trans⟩

private def levelEquivalentSetoid (k : ℕ) :
    Setoid (Σ κ : Type, DirectedDiagram (d := d) h H κ) where
  r D E := D.snd.LevelEquivalent E.snd k
  iseqv := ⟨fun D => .refl D.snd k, .symm, .trans⟩

/-- Directed diagrams for the wall spaces `H`, modulo equivalence at every order. -/
def EquivalenceClass : Type _ := Quotient (equivalentSetoid (d := d) h H)

/-- Directed diagrams for the wall spaces `H`, modulo equivalence at order `k`. -/
def LevelEquivalenceClass (k : ℕ) : Type _ := Quotient (levelEquivalentSetoid (d := d) h H k)

end Definitions

variable {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ} {k l : ℕ}

/-- The equivalence class of a directed diagram. -/
def equivalenceClass (D : DirectedDiagram (d := d) h H ι) : EquivalenceClass (d := d) h H :=
  Quotient.mk _ ⟨_, D.exists_countable_refinement.choose_spec.choose_spec.choose⟩

/-- The order-`k` equivalence class of a directed diagram. -/
def levelEquivalenceClass (D : DirectedDiagram (d := d) h H ι) (k : ℕ) :
    LevelEquivalenceClass (d := d) h H k :=
  Quotient.mk _ ⟨_, D.exists_countable_refinement.choose_spec.choose_spec.choose⟩

private theorem equivalent_representative (D : DirectedDiagram (d := d) h H ι) :
    D.Equivalent D.exists_countable_refinement.choose_spec.choose_spec.choose :=
  D.exists_countable_refinement.choose_spec.choose_spec.choose_spec.some.equivalent

/-- Two directed diagrams have the same class exactly when they are equivalent. -/
@[simp]
theorem equivalenceClass_eq_iff {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H κ} :
    D.equivalenceClass = E.equivalenceClass ↔ D.Equivalent E := by
  refine Quotient.eq.trans ⟨fun hDE => ?_, fun hDE => ?_⟩
  · exact (D.equivalent_representative.trans hDE).trans E.equivalent_representative.symm
  · exact (D.equivalent_representative.symm.trans hDE).trans E.equivalent_representative

/-- Two directed diagrams have the same order-`k` class exactly when they are equivalent at
order `k`. -/
@[simp]
theorem levelEquivalenceClass_eq_iff {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H κ} :
    D.levelEquivalenceClass k = E.levelEquivalenceClass k ↔ D.LevelEquivalent E k := by
  have hD := D.equivalent_representative.levelEquivalent k
  have hE := E.equivalent_representative.levelEquivalent k
  exact Quotient.eq.trans ⟨fun hDE => (hD.trans hDE).trans hE.symm,
    fun hDE => (hD.symm.trans hDE).trans hE⟩

namespace EquivalenceClass

/-- Every class is the class of a directed diagram indexed by a type in the lowest universe. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : EquivalenceClass (d := d) h H → Prop}
    (mk : ∀ {κ : Type} (D : DirectedDiagram (d := d) h H κ), motive D.equivalenceClass)
    (c : EquivalenceClass (d := d) h H) : motive c := by
  induction c using Quotient.inductionOn with
  | h D =>
    have hD : D.snd.equivalenceClass = Quotient.mk _ D :=
      Quotient.sound D.snd.equivalent_representative.symm
    exact hD ▸ mk D.snd

/-- A function of directed diagrams that respects equivalence descends to classes. -/
def lift {α : Sort*} (f : ∀ κ : Type, DirectedDiagram (d := d) h H κ → α)
    (hf : ∀ (κ κ' : Type) (D : DirectedDiagram (d := d) h H κ)
      (E : DirectedDiagram (d := d) h H κ'), D.Equivalent E → f κ D = f κ' E) :
    EquivalenceClass (d := d) h H → α :=
  Quotient.lift (fun D => f D.fst D.snd) fun _ _ => hf _ _ _ _

/-- The descended function takes its original value on the class of a diagram. -/
@[simp]
theorem lift_equivalenceClass {α : Sort*} (f : ∀ κ : Type, DirectedDiagram (d := d) h H κ → α)
    (hf : ∀ (κ κ' : Type) (D : DirectedDiagram (d := d) h H κ)
      (E : DirectedDiagram (d := d) h H κ'), D.Equivalent E → f κ D = f κ' E)
    {κ : Type} (D : DirectedDiagram (d := d) h H κ) :
    lift f hf D.equivalenceClass = f κ D :=
  hf _ _ _ _ D.equivalent_representative.symm

/-- Compute a descended function on the class of a diagram with an arbitrary index type from its
values on the equivalent diagrams indexed by types in the lowest universe. -/
theorem lift_equivalenceClass_eq_of_forall {α : Sort*}
    {f : ∀ κ : Type, DirectedDiagram (d := d) h H κ → α}
    {hf : ∀ (κ κ' : Type) (D : DirectedDiagram (d := d) h H κ)
      (E : DirectedDiagram (d := d) h H κ'), D.Equivalent E → f κ D = f κ' E}
    {D : DirectedDiagram (d := d) h H ι} {a : α}
    (ha : ∀ (κ : Type) (E : DirectedDiagram (d := d) h H κ), D.Equivalent E → f κ E = a) :
    lift f hf D.equivalenceClass = a :=
  ha _ _ D.equivalent_representative

/-- The order-`k` class of a class of directed diagrams. -/
def level (c : EquivalenceClass (d := d) h H) (k : ℕ) : LevelEquivalenceClass (d := d) h H k :=
  c.lift (fun _ D => D.levelEquivalenceClass k) fun _ _ _ _ hDE =>
    levelEquivalenceClass_eq_iff.mpr (hDE.levelEquivalent k)

/-- The order-`k` class of the class of a diagram is the order-`k` class of the diagram. -/
@[simp]
theorem level_equivalenceClass (D : DirectedDiagram (d := d) h H ι) (k : ℕ) :
    D.equivalenceClass.level k = D.levelEquivalenceClass k :=
  lift_equivalenceClass_eq_of_forall fun _ _ hDE =>
    levelEquivalenceClass_eq_iff.mpr (hDE.levelEquivalent k).symm

/-- Classes with the same order-`k` class for every `k` are equal. -/
@[ext]
theorem ext {c c' : EquivalenceClass (d := d) h H} (hc : ∀ k, c.level k = c'.level k) :
    c = c' := by
  induction c with | mk D
  induction c' with | mk E
  simpa only [level_equivalenceClass, levelEquivalenceClass_eq_iff, ← equivalent_iff,
    ← equivalenceClass_eq_iff] using hc

/-- A class is consistent when the diagrams representing it are consistent. -/
def IsConsistent (c : EquivalenceClass (d := d) h H) : Prop :=
  c.lift (fun _ D => D.IsConsistent) fun _ _ _ _ hDE => propext hDE.isConsistent_iff

/-- The class of a diagram is consistent exactly when the diagram is consistent. -/
@[simp]
theorem isConsistent_equivalenceClass {D : DirectedDiagram (d := d) h H ι} :
    D.equivalenceClass.IsConsistent ↔ D.IsConsistent :=
  Iff.of_eq <| lift_equivalenceClass_eq_of_forall fun _ _ hDE => propext hDE.isConsistent_iff.symm

end EquivalenceClass

namespace LevelEquivalenceClass

/-- Every order-`k` class is the order-`k` class of a directed diagram indexed by a type in the
lowest universe. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : LevelEquivalenceClass (d := d) h H k → Prop}
    (mk : ∀ {κ : Type} (D : DirectedDiagram (d := d) h H κ), motive (D.levelEquivalenceClass k))
    (c : LevelEquivalenceClass (d := d) h H k) : motive c := by
  induction c using Quotient.inductionOn with
  | h D =>
    have hD : D.snd.levelEquivalenceClass k = Quotient.mk _ D :=
      Quotient.sound (D.snd.equivalent_representative.levelEquivalent k).symm
    exact hD ▸ mk D.snd

/-- A function of directed diagrams that respects equivalence at order `k` descends to order-`k`
classes. -/
def lift {α : Sort*} (f : ∀ κ : Type, DirectedDiagram (d := d) h H κ → α)
    (hf : ∀ (κ κ' : Type) (D : DirectedDiagram (d := d) h H κ)
      (E : DirectedDiagram (d := d) h H κ'), D.LevelEquivalent E k → f κ D = f κ' E) :
    LevelEquivalenceClass (d := d) h H k → α :=
  Quotient.lift (fun D => f D.fst D.snd) fun _ _ => hf _ _ _ _

/-- The descended function takes its original value on the order-`k` class of a diagram. -/
@[simp]
theorem lift_levelEquivalenceClass {α : Sort*}
    (f : ∀ κ : Type, DirectedDiagram (d := d) h H κ → α)
    (hf : ∀ (κ κ' : Type) (D : DirectedDiagram (d := d) h H κ)
      (E : DirectedDiagram (d := d) h H κ'), D.LevelEquivalent E k → f κ D = f κ' E)
    {κ : Type} (D : DirectedDiagram (d := d) h H κ) :
    lift f hf (D.levelEquivalenceClass k) = f κ D :=
  hf _ _ _ _ (D.equivalent_representative.levelEquivalent k).symm

/-- Compute a descended function on the order-`k` class of a diagram with an arbitrary index type
from its values on the diagrams equivalent at order `k` and indexed by types in the lowest
universe. -/
theorem lift_levelEquivalenceClass_eq_of_forall {α : Sort*}
    {f : ∀ κ : Type, DirectedDiagram (d := d) h H κ → α}
    {hf : ∀ (κ κ' : Type) (D : DirectedDiagram (d := d) h H κ)
      (E : DirectedDiagram (d := d) h H κ'), D.LevelEquivalent E k → f κ D = f κ' E}
    {D : DirectedDiagram (d := d) h H ι} {a : α}
    (ha : ∀ (κ : Type) (E : DirectedDiagram (d := d) h H κ), D.LevelEquivalent E k → f κ E = a) :
    lift f hf (D.levelEquivalenceClass k) = a :=
  ha _ _ (D.equivalent_representative.levelEquivalent k)

/-- Every order-`k` class is the order-`k` class of a class. -/
theorem level_surjective (k : ℕ) :
    Function.Surjective fun c : EquivalenceClass (d := d) h H => c.level k := fun c => by
  induction c with | mk D
  exact ⟨D.equivalenceClass, EquivalenceClass.level_equivalenceClass D k⟩

/-- Lower the order of an order-`l` class to `k ≤ l`. -/
def truncate (hkl : k ≤ l) (c : LevelEquivalenceClass (d := d) h H l) :
    LevelEquivalenceClass (d := d) h H k :=
  c.lift (fun _ D => D.levelEquivalenceClass k) fun _ _ _ _ hDE =>
    levelEquivalenceClass_eq_iff.mpr (hDE.mono hkl)

/-- Lowering the order of the order-`l` class of a diagram gives its order-`k` class. -/
@[simp]
theorem truncate_levelEquivalenceClass (hkl : k ≤ l) (D : DirectedDiagram (d := d) h H ι) :
    (D.levelEquivalenceClass l).truncate hkl = D.levelEquivalenceClass k :=
  lift_levelEquivalenceClass_eq_of_forall fun _ _ hDE =>
    levelEquivalenceClass_eq_iff.mpr (hDE.mono hkl).symm

/-- Lowering the order twice is lowering it once. -/
@[simp]
theorem truncate_truncate {m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m)
    (c : LevelEquivalenceClass (d := d) h H m) :
    (c.truncate hlm).truncate hkl = c.truncate (hkl.trans hlm) := by
  induction c with | mk D
  simp

/-- The order-`k` class of a class is obtained by lowering the order of its order-`l` class. -/
@[simp]
theorem truncate_level (hkl : k ≤ l) (c : EquivalenceClass (d := d) h H) :
    (c.level l).truncate hkl = c.level k := by
  induction c with | mk D
  simp

end LevelEquivalenceClass

/-! ### Changing coefficients -/

section Map

variable {L' L'' : Type*}
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  {ℳ : Γ → Submodule R L'} {ℋ : Γ → Submodule R L''}
  [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ] [IsPositiveGrading d ℳ] [IsPositiveGrading d ℋ]
  {H' : DirectedWallSpaces ρ ℳ} {H'' : DirectedWallSpaces ρ ℋ}
  (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
  (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m)

/-- Apply a fixed-degree coefficient map to a class of directed diagrams. -/
def EquivalenceClass.map (c : EquivalenceClass (d := d) h H) : EquivalenceClass (d := d) h H' :=
  c.lift (fun _ D => (D.map f hf).equivalenceClass) fun _ _ _ _ hDE =>
    equivalenceClass_eq_iff.mpr (hDE.map f hf)

/-- Apply a fixed-degree coefficient map to an order-`k` class of directed diagrams. -/
def LevelEquivalenceClass.map (c : LevelEquivalenceClass (d := d) h H k) :
    LevelEquivalenceClass (d := d) h H' k :=
  c.lift (fun _ D => (D.map f hf).levelEquivalenceClass k) fun _ _ _ _ hDE =>
    levelEquivalenceClass_eq_iff.mpr (hDE.map f hf)

/-- The image of the class of a diagram is the class of the mapped diagram. -/
@[simp]
theorem EquivalenceClass.map_equivalenceClass (D : DirectedDiagram (d := d) h H ι) :
    D.equivalenceClass.map f hf = (D.map f hf).equivalenceClass :=
  lift_equivalenceClass_eq_of_forall fun _ _ hDE => equivalenceClass_eq_iff.mpr (hDE.map f hf).symm

/-- The image of the order-`k` class of a diagram is the order-`k` class of the mapped diagram. -/
@[simp]
theorem LevelEquivalenceClass.map_levelEquivalenceClass (D : DirectedDiagram (d := d) h H ι) :
    (D.levelEquivalenceClass k).map f hf = (D.map f hf).levelEquivalenceClass k :=
  lift_levelEquivalenceClass_eq_of_forall fun _ _ hDE =>
    levelEquivalenceClass_eq_iff.mpr (hDE.map f hf).symm

namespace EquivalenceClass

/-- Changing coefficients commutes with taking order-`k` classes. -/
@[simp]
theorem level_map (c : EquivalenceClass (d := d) h H) (k : ℕ) :
    (c.map f hf).level k = (c.level k).map f hf := by
  induction c with | mk D
  simp

/-- The identity on coefficients fixes every class. -/
@[simp]
theorem map_id (c : EquivalenceClass (d := d) h H) :
    c.map (GradedLieHom.id ℒ) (fun _ _ _ hx => by simpa using hx) = c := by
  induction c with | mk D
  rw [map_equivalenceClass, DirectedDiagram.map_id]

/-- Successive coefficient maps of classes agree with any fixed-degree map acting as their
composite. -/
theorem map_map (c : EquivalenceClass (d := d) h H)
    (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (hg : ∀ n m, ∀ x ∈ H'.wall n m, g x ∈ H''.wall n m)
    (k : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hk : ∀ x, k x = g (f x)) :
    (c.map f hf).map g hg = c.map k
      (fun n m x hx => hk x ▸ hg n m (f x) (hf n m x hx)) := by
  induction c with | mk D
  rw [map_equivalenceClass, map_equivalenceClass, map_equivalenceClass,
    D.map_map f hf g hg k hk]

end EquivalenceClass

end Map

/-! ### Changing coordinates -/

section Image

variable {Γ' Λ' V' L' : Type*} [AddCommGroup Γ'] [DecidableEq Γ'] [AddCommGroup Λ']
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {ρ' : Γ' →+ Λ'} {ℳ : Γ' → Submodule R L'} {d' : PositiveDegrees Γ'}
  [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ]
  {i' : Λ' →+ V'} {h' : Toric.IsIntegralLattice i'} {H' : DirectedWallSpaces ρ' ℳ}
  (e : Toric.IntegralAffineEquiv h h') (E : DirectedWallSpaces.CoordinateChange d d' H H')
  (hE : E.tangentEquiv = e.latticeEquiv)

/-- Transport a class of directed diagrams through compatible coordinate changes. -/
def EquivalenceClass.image (c : EquivalenceClass (d := d) h H) :
    EquivalenceClass (d := d') h' H' :=
  c.lift (fun _ D => (D.image e E hE).equivalenceClass) fun _ _ _ _ hDF =>
    equivalenceClass_eq_iff.mpr (hDF.image e E hE)

/-- Transport an order-`l` class through compatible coordinate changes to an order-`k` class, for
`l` at least the cutoff modulus of `k`. -/
def LevelEquivalenceClass.image (hl : E.degreeMap.modulus k ≤ l)
    (c : LevelEquivalenceClass (d := d) h H l) : LevelEquivalenceClass (d := d') h' H' k :=
  c.lift (fun _ D => (D.image e E hE).levelEquivalenceClass k) fun _ _ _ _ hDF =>
    levelEquivalenceClass_eq_iff.mpr (hDF.image e E hE hl)

/-- The image of the class of a diagram is the class of the transported diagram. -/
@[simp]
theorem EquivalenceClass.image_equivalenceClass (D : DirectedDiagram (d := d) h H ι) :
    D.equivalenceClass.image e E hE = (D.image e E hE).equivalenceClass :=
  lift_equivalenceClass_eq_of_forall fun _ _ hDF =>
    equivalenceClass_eq_iff.mpr (hDF.image e E hE).symm

/-- The image of the order-`l` class of a diagram is the order-`k` class of the transported
diagram. -/
@[simp]
theorem LevelEquivalenceClass.image_levelEquivalenceClass (hl : E.degreeMap.modulus k ≤ l)
    (D : DirectedDiagram (d := d) h H ι) :
    (D.levelEquivalenceClass l).image e E hE hl = (D.image e E hE).levelEquivalenceClass k :=
  lift_levelEquivalenceClass_eq_of_forall fun _ _ hDF =>
    levelEquivalenceClass_eq_iff.mpr (hDF.image e E hE hl).symm

namespace EquivalenceClass

/-- The order-`k` class of a transported class is computed at any source order covering the cutoff
modulus of `k`. -/
theorem level_image (hl : E.degreeMap.modulus k ≤ l) (c : EquivalenceClass (d := d) h H) :
    (c.image e E hE).level k = (c.level l).image e E hE hl := by
  induction c with | mk D
  simp

/-- The identity coordinate change fixes every class. -/
@[simp]
theorem image_refl (c : EquivalenceClass (d := d) h H) :
    c.image (Toric.IntegralAffineEquiv.refl h) (DirectedWallSpaces.CoordinateChange.refl d H)
      (by simp) = c := by
  induction c with | mk D
  rw [image_equivalenceClass, DirectedDiagram.image_refl]

/-- Successive coordinate changes compose on classes. -/
theorem image_image {Γ'' Λ'' V'' L'' : Type*} [AddCommGroup Γ''] [DecidableEq Γ'']
    [AddCommGroup Λ''] [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
    [NormedAddCommGroup V''] [NormedSpace ℝ V''] {ρ'' : Γ'' →+ Λ''} {ℋ : Γ'' → Submodule R L''}
    {d'' : PositiveDegrees Γ''} [GradedLieAlgebra ℋ] [IsPositiveGrading d'' ℋ]
    {i'' : Λ'' →+ V''} {h'' : Toric.IsIntegralLattice i''} {H'' : DirectedWallSpaces ρ'' ℋ}
    (f : Toric.IntegralAffineEquiv h' h'') (F : DirectedWallSpaces.CoordinateChange d' d'' H' H'')
    (hF : F.tangentEquiv = f.latticeEquiv) (c : EquivalenceClass (d := d) h H) :
    (c.image e E hE).image f F hF = c.image (e.trans f) (E.trans F) (by simp [hE, hF]) := by
  induction c with | mk D
  rw [image_equivalenceClass, image_equivalenceClass, image_equivalenceClass,
    DirectedDiagram.image_image]

end EquivalenceClass

end Image

end TauCeti.DirectedDiagram
