/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Basic
import TauCeti.CategoryTheory.EqToHom

/-!
# Homomorphisms of Barsotti–Tate groups

A homomorphism `G ⟶ H` of Barsotti–Tate groups over `S`, of any two heights, is a family of
homomorphisms of group schemes `Gᵥ ⟶ Hᵥ` compatible with the transitions. Those of one height `h`
form a category, in which an isomorphism is a compatible system of isomorphisms of the finite
levels.

A homomorphism `A ⟶ B` of commutative group schemes restricts to a homomorphism
`A[p^∞] ⟶ B[p^∞]`, and formation of `A[p^∞]` commutes with base change.

## Main definitions

* `TauCeti.AlgebraicGeometry.BarsottiTate.Hom`: homomorphisms of Barsotti–Tate groups, with
  composition `Hom.comp` and base change `Hom.baseChange`; they are the morphisms of the category
  `BarsottiTate S p h`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.isoMk`: the isomorphism given by a compatible system of
  isomorphisms of the levels.
* `TauCeti.AlgebraicGeometry.BarsottiTate.baseChangeFunctor`: base change, as a functor.
* `TauCeti.AlgebraicGeometry.BarsottiTate.ofTorsionMap`: the homomorphism `A[p^∞] ⟶ B[p^∞]` induced
  by a homomorphism `A ⟶ B` of commutative group schemes.
* `TauCeti.AlgebraicGeometry.BarsottiTate.ofTorsionBaseChangeIso`: the base change of `A[p^∞]` is
  the Barsotti–Tate group of the base change of `A`.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.mulP_comp_level`: homomorphisms commute with the
  multiplications by `p` from `Gᵥ₊₁` to `Gᵥ`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.isIso_iff_forall_isIso_level`: a homomorphism is an
  isomorphism exactly when it is one on every level.

## References

* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 5.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open TauCeti.GroupScheme

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable {S : Scheme.{u}} {p h : ℕ}

/-! ### Homomorphisms -/

variable {h₁ h₂ h₃ : ℕ}

/-- **A homomorphism of Barsotti–Tate groups** `G ⟶ H`: homomorphisms `Gᵥ ⟶ Hᵥ` of the levels,
compatible with the transitions. The heights of `G` and `H` need not agree. -/
@[ext]
structure Hom (G : BarsottiTate S p h₁) (H : BarsottiTate S p h₂) where
  /-- The homomorphism `Gᵥ ⟶ Hᵥ` on the levels. -/
  level (v : ℕ) : G.level v ⟶ H.level v
  /-- The homomorphisms on the levels are compatible with the transitions. -/
  transition_comp_level (v : ℕ) :
    G.transition v ≫ level (v + 1) = level v ≫ H.transition v

/-- The identity homomorphism of a Barsotti–Tate group. Exposed, like `Hom.comp`, so that the
identity and composition of the category are levelwise by definition. -/
@[expose]
noncomputable def Hom.id (G : BarsottiTate S p h) : Hom G G where
  level v := 𝟙 _
  transition_comp_level v := by simp

/-- The levelwise composite of homomorphisms of Barsotti–Tate groups, of any three heights. -/
@[expose]
noncomputable def Hom.comp {G : BarsottiTate S p h₁} {H : BarsottiTate S p h₂}
    {K : BarsottiTate S p h₃} (f : Hom G H) (g : Hom H K) : Hom G K where
  level v := f.level v ≫ g.level v
  transition_comp_level v := by
    rw [← Category.assoc, f.transition_comp_level, Category.assoc, g.transition_comp_level,
      Category.assoc]

/-- The composite of homomorphisms of Barsotti–Tate groups is given levelwise. -/
@[simp]
theorem Hom.comp_level {G : BarsottiTate S p h₁} {H : BarsottiTate S p h₂}
    {K : BarsottiTate S p h₃} (f : Hom G H) (g : Hom H K) (v : ℕ) :
    (f.comp g).level v = f.level v ≫ g.level v :=
  (rfl)

/-- Barsotti–Tate groups of height `h` over `S` form a category, with levelwise composition. -/
noncomputable instance : Category (BarsottiTate S p h) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

/-- `Hom.id` is the identity in the category of Barsotti–Tate groups of one height. -/
@[simp]
theorem Hom.id_eq_id (G : BarsottiTate S p h) : Hom.id G = 𝟙 G :=
  (rfl)

/-- Between Barsotti–Tate groups of one height, `Hom.comp` is composition in the category. -/
@[simp]
theorem Hom.comp_eq_comp {G H K : BarsottiTate S p h} (f : G ⟶ H) (g : H ⟶ K) :
    Hom.comp f g = f ≫ g :=
  (rfl)

variable {G H K : BarsottiTate S p h}

/-- Homomorphisms of Barsotti–Tate groups are determined by their values on the levels. -/
@[ext]
theorem hom_ext {f g : G ⟶ H} (hfg : ∀ v, f.level v = g.level v) : f = g :=
  Hom.ext (funext hfg)

/-- Homomorphisms of Barsotti–Tate groups are compatible with the transitions. -/
@[reassoc]
theorem transition_comp_level {G : BarsottiTate S p h₁} {H : BarsottiTate S p h₂} (f : Hom G H)
    (v : ℕ) : G.transition v ≫ f.level (v + 1) = f.level v ≫ H.transition v :=
  f.transition_comp_level v

/-- The identity of a Barsotti–Tate group is the identity on every level. -/
@[simp]
theorem id_level (G : BarsottiTate S p h) (v : ℕ) : Hom.level (𝟙 G) v = 𝟙 (G.level v) :=
  (rfl)

/-- Homomorphisms of Barsotti–Tate groups are composed levelwise. -/
@[reassoc, simp]
theorem comp_level (f : G ⟶ H) (g : H ⟶ K) (v : ℕ) :
    (f ≫ g).level v = f.level v ≫ g.level v :=
  (rfl)

/-- **An isomorphism of Barsotti–Tate groups** from a compatible system of isomorphisms of the
levels. -/
noncomputable def isoMk (e : ∀ v, G.level v ≅ H.level v)
    (he : ∀ v, G.transition v ≫ (e (v + 1)).hom = (e v).hom ≫ H.transition v) : G ≅ H where
  hom := { level v := (e v).hom, transition_comp_level := he }
  inv :=
    { level v := (e v).inv
      transition_comp_level v := by
        rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc] }
  hom_inv_id := hom_ext fun v ↦ (e v).hom_inv_id
  inv_hom_id := hom_ext fun v ↦ (e v).inv_hom_id

/-- The forward map of `isoMk e he` is `(e v).hom` on the level `v`. -/
@[simp]
theorem isoMk_hom_level (e : ∀ v, G.level v ≅ H.level v)
    (he : ∀ v, G.transition v ≫ (e (v + 1)).hom = (e v).hom ≫ H.transition v) (v : ℕ) :
    (isoMk e he).hom.level v = (e v).hom :=
  (rfl)

/-- The inverse map of `isoMk e he` is `(e v).inv` on the level `v`. -/
@[simp]
theorem isoMk_inv_level (e : ∀ v, G.level v ≅ H.level v)
    (he : ∀ v, G.transition v ≫ (e (v + 1)).hom = (e v).hom ≫ H.transition v) (v : ℕ) :
    (isoMk e he).inv.level v = (e v).inv :=
  (rfl)

/-- An isomorphism of Barsotti–Tate groups is an isomorphism on every level. -/
instance isIso_level (f : G ⟶ H) [IsIso f] (v : ℕ) : IsIso (f.level v) :=
  ⟨(inv f).level v, by rw [← comp_level, IsIso.hom_inv_id, id_level],
    by rw [← comp_level, IsIso.inv_hom_id, id_level]⟩

/-- **A homomorphism of Barsotti–Tate groups is an isomorphism exactly when it is an isomorphism on
every level.** -/
theorem isIso_iff_forall_isIso_level (f : G ⟶ H) : IsIso f ↔ ∀ v, IsIso (f.level v) :=
  ⟨fun _ _ ↦ inferInstance, fun _ ↦
    (isoMk (fun v ↦ asIso (f.level v)) (transition_comp_level f)).isIso_hom⟩

/-- **Homomorphisms of Barsotti–Tate groups commute with the multiplications by `p`** from the level
`v + 1` to the level `v`. -/
@[reassoc]
theorem mulP_comp_level {G : BarsottiTate S p h₁} {H : BarsottiTate S p h₂} (f : Hom G H)
    (v : ℕ) :
    G.mulP v ≫ f.level v = f.level (v + 1) ≫ H.mulP v := by
  rw [← cancel_mono (H.transition v), Category.assoc, Category.assoc, ← transition_comp_level]
  ext1
  apply Grp.hom_ext
  simp only [FiniteFlatCommGroupScheme.comp_hom, Grp.comp_hom_hom,
    mulP_hom_hom_hom_transition, mulP_hom_hom_hom_transition_assoc, GrpObj.zpow_comp,
    GrpObj.comp_zpow, Category.id_comp, Category.comp_id]

/-! ### Base change -/

/-- **Base change of a homomorphism of Barsotti–Tate groups**, of any two heights. Exposed so that
its levels are the base changes of the levels by definition. -/
@[expose]
noncomputable def Hom.baseChange {G : BarsottiTate S p h₁} {H : BarsottiTate S p h₂}
    (f : Hom G H) {T : Scheme.{u}} (s : T ⟶ S) : Hom (G.baseChange s) (H.baseChange s) where
  level v := (FiniteFlatCommGroupScheme.baseChangeFunctor s).map (f.level v)
  transition_comp_level v :=
    ((FiniteFlatCommGroupScheme.baseChangeFunctor s).map_comp _ _).symm.trans <|
      (congrArg (FiniteFlatCommGroupScheme.baseChangeFunctor s).map
        (transition_comp_level f v)).trans
          ((FiniteFlatCommGroupScheme.baseChangeFunctor s).map_comp _ _)

/-- The base change of a homomorphism of Barsotti–Tate groups is given levelwise. -/
@[simp]
theorem Hom.baseChange_level {G : BarsottiTate S p h₁} {H : BarsottiTate S p h₂} (f : Hom G H)
    {T : Scheme.{u}} (s : T ⟶ S) (v : ℕ) :
    (f.baseChange s).level v = (FiniteFlatCommGroupScheme.baseChangeFunctor s).map (f.level v) :=
  (rfl)

/-- Base change of homomorphisms of Barsotti–Tate groups respects composition. -/
theorem Hom.baseChange_comp {G : BarsottiTate S p h₁} {H : BarsottiTate S p h₂}
    {K : BarsottiTate S p h₃} (f : Hom G H) (g : Hom H K) {T : Scheme.{u}} (s : T ⟶ S) :
    (f.comp g).baseChange s = (f.baseChange s).comp (g.baseChange s) :=
  Hom.ext <| funext fun v ↦
    (FiniteFlatCommGroupScheme.baseChangeFunctor s).map_comp (f.level v) (g.level v)

/-- Base change of homomorphisms of Barsotti–Tate groups preserves the identity. -/
theorem Hom.baseChange_id (G : BarsottiTate S p h) {T : Scheme.{u}} (s : T ⟶ S) :
    (Hom.id G).baseChange s = Hom.id (G.baseChange s) :=
  Hom.ext <| funext fun v ↦ (FiniteFlatCommGroupScheme.baseChangeFunctor s).map_id (G.level v)

/-- **Base change of Barsotti–Tate groups**, as a functor. The object map is exposed so that
homomorphisms between base changes have their usual types. -/
@[expose]
noncomputable def baseChangeFunctor {T : Scheme.{u}} (s : T ⟶ S) :
    BarsottiTate S p h ⥤ BarsottiTate T p h where
  obj G := G.baseChange s
  map f := Hom.baseChange f s
  map_id G := Hom.baseChange_id G s
  map_comp f g := Hom.baseChange_comp f g s

/-- The base-change functor sends `G` to its base change. -/
@[simp]
theorem baseChangeFunctor_obj {T : Scheme.{u}} (s : T ⟶ S) (G : BarsottiTate S p h) :
    (baseChangeFunctor s).obj G = G.baseChange s :=
  (rfl)

/-- The base-change functor sends a homomorphism to its base change. -/
@[simp]
theorem baseChangeFunctor_map {T : Scheme.{u}} (s : T ⟶ S) (f : G ⟶ H) :
    (baseChangeFunctor s).map f = Hom.baseChange f s :=
  (rfl)

/-! ### Functoriality of the Barsotti–Tate group of `p`-power torsion -/

section OfTorsion

variable {A B C : CommGrp (Over S)}
  [∀ v, IsFinite ((A.torsionTower p).obj v).X.hom]
  [∀ v, Flat ((A.torsionTower p).obj v).X.hom]
  [∀ v, LocallyOfFinitePresentation ((A.torsionTower p).obj v).X.hom]
  [∀ v, IsFinite ((B.torsionTower p).obj v).X.hom]
  [∀ v, Flat ((B.torsionTower p).obj v).X.hom]
  [∀ v, LocallyOfFinitePresentation ((B.torsionTower p).obj v).X.hom]
  [∀ v, IsFinite ((C.torsionTower p).obj v).X.hom]
  [∀ v, Flat ((C.torsionTower p).obj v).X.hom]
  [∀ v, LocallyOfFinitePresentation ((C.torsionTower p).obj v).X.hom]
  (hA : ∀ v s, ((A.torsionTower p).obj v).X.hom.finrank s = p ^ (h₁ * v))
  (hB : ∀ v s, ((B.torsionTower p).obj v).X.hom.finrank s = p ^ (h₂ * v))
  (hC : ∀ v s, ((C.torsionTower p).obj v).X.hom.finrank s = p ^ (h₃ * v))

/-- **The homomorphism `A[p^∞] ⟶ B[p^∞]`** induced by a homomorphism `f : A ⟶ B` of commutative
group schemes, given on the levels by the restrictions `A[p ^ v] ⟶ B[p ^ v]` of `f`. -/
noncomputable def ofTorsionMap (f : A ⟶ B) :
    Hom (ofTorsion A p h₁ hA) (ofTorsion B p h₂ hB) where
  level v := FiniteFlatCommGroupScheme.homMk ((CommGrp.torsionTowerMap f p).app v)
  transition_comp_level v := FiniteFlatCommGroupScheme.hom_ext _ _
    ((CommGrp.torsionTowerMap f p).naturality (homOfLE (Nat.le_succ v)))

/-- On the level `v`, the homomorphism `A[p^∞] ⟶ B[p^∞]` induced by `f` is the restriction
`A[p ^ v] ⟶ B[p ^ v]` of `f`. -/
@[simp]
theorem ofTorsionMap_level_hom_hom_hom (f : A ⟶ B) (v : ℕ) :
    ((ofTorsionMap hA hB f).level v).hom.hom.hom = torsionMap f ((p : ℤ) ^ v) :=
  CommGrp.torsionTowerMap_app f p v

/-- The identity of `A` induces the identity of `A[p^∞]`. -/
@[simp]
theorem ofTorsionMap_id : ofTorsionMap hA hA (𝟙 A) = 𝟙 (ofTorsion A p h₁ hA) :=
  hom_ext fun v ↦ FiniteFlatCommGroupScheme.hom_ext _ _ <|
    congrArg (NatTrans.app · v) (CommGrp.torsionTowerMap_id A p)

/-- Composing the induced homomorphisms of Barsotti–Tate groups, of any three heights, gives the
homomorphism induced by the composite. -/
theorem ofTorsionMap_comp_ofTorsionMap (f : A ⟶ B) (g : B ⟶ C) :
    (ofTorsionMap hA hB f).comp (ofTorsionMap hB hC g) = ofTorsionMap hA hC (f ≫ g) :=
  Hom.ext <| funext fun v ↦ FiniteFlatCommGroupScheme.hom_ext _ _ <|
    (congrArg (NatTrans.app · v) (CommGrp.torsionTowerMap_comp f g p)).symm

/-- The homomorphism of Barsotti–Tate groups induced by a composite is the composite of the induced
homomorphisms. -/
theorem ofTorsionMap_comp (hA : ∀ v s, ((A.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v))
    (hB : ∀ v s, ((B.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v))
    (hC : ∀ v s, ((C.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v))
    (f : A ⟶ B) (g : B ⟶ C) :
    Eq (α := ofTorsion A p h hA ⟶ ofTorsion C p h hC) (ofTorsionMap hA hC (f ≫ g))
      (ofTorsionMap hA hB f ≫ ofTorsionMap hB hC g) :=
  (ofTorsionMap_comp_ofTorsionMap hA hB hC f g).symm

variable {T : Scheme.{u}} (s : T ⟶ S) {D : CommGrp (Over T)}
  [∀ v, IsFinite ((D.torsionTower p).obj v).X.hom]
  [∀ v, Flat ((D.torsionTower p).obj v).X.hom]
  [∀ v, LocallyOfFinitePresentation ((D.torsionTower p).obj v).X.hom]
  (hD : ∀ v t, ((D.torsionTower p).obj v).X.hom.finrank t = p ^ (h₁ * v))

/-- **Formation of `A[p^∞]` commutes with base change.** If `D` is a base change of `A` along
`s : T ⟶ S`, then the base change of `A[p^∞]` is `D[p^∞]`. -/
noncomputable def ofTorsionBaseChangeIso (e : (Over.pullback s).mapCommGrp.obj A ≅ D) :
    (ofTorsion A p h₁ hA).baseChange s ≅ ofTorsion D p h₁ hD :=
  isoMk (fun v ↦ FiniteFlatCommGroupScheme.isoMk
      (eqToIso (((ofTorsion A p h₁ hA).level v).grpMk_baseChange s) ≪≫
        ((A.torsionTowerBaseChangeIso p s).app v ≪≫
          ((CommGrp.torsionTowerFunctor T p).mapIso e).app v))) fun v ↦ by
    -- the base-changed transition is the base change of the transition of the torsion tower, up to
    -- the identifications `grpMk_baseChange` of the levels
    rw [FiniteFlatCommGroupScheme.isoMk_hom, FiniteFlatCommGroupScheme.isoMk_hom]
    have w := (TauCeti.eqToHom_conjugate_square
      (((ofTorsion A p h₁ hA).level v).grpMk_baseChange s)
      (((ofTorsion A p h₁ hA).level (v + 1)).grpMk_baseChange s) rfl rfl _ _ _ _).2
        ((A.torsionTowerBaseChangeIso p s ≪≫
          (CommGrp.torsionTowerFunctor T p).mapIso e).hom.naturality (homOfLE (Nat.le_succ v)))
    simp only [eqToHom_refl, Category.comp_id] at w
    exact FiniteFlatCommGroupScheme.hom_ext _ _ w

/-- The comparison of `A[p^∞]` with the Barsotti–Tate group of a base change `D` of `A` is
compatible with the inclusions of the torsion subgroups into `A` and `D`. -/
@[reassoc, simp]
theorem ofTorsionBaseChangeIso_hom_level_torsionι (e : (Over.pullback s).mapCommGrp.obj A ≅ D)
    (v : ℕ) :
    ((ofTorsionBaseChangeIso hA s hD e).hom.level v).hom.hom.hom ≫ torsionι D ((p : ℤ) ^ v) =
      (eqToHom (((ofTorsion A p h₁ hA).level v).grpMk_baseChange s)).hom.hom ≫
        (Over.pullback s).map (torsionι A ((p : ℤ) ^ v)) ≫ e.hom.hom.hom.hom := by
  -- the comparison is the base-change isomorphism of the `p ^ v`-torsion followed by the
  -- restriction of `e`
  have hι : ((torsionBaseChangeIso A s ((p : ℤ) ^ v)).hom.hom.hom ≫
      torsionMap e.hom ((p : ℤ) ^ v)) ≫ torsionι D ((p : ℤ) ^ v) =
        (Over.pullback s).map (torsionι A ((p : ℤ) ^ v)) ≫ e.hom.hom.hom.hom := by
    rw [Category.assoc, torsionMap_ι, torsionBaseChangeIso_hom_hom_hom_torsionι_assoc]
    rfl
  have hb : ((A.torsionTowerBaseChangeIso p s).hom.app v).hom.hom =
      (torsionBaseChangeIso A s ((p : ℤ) ^ v)).hom.hom.hom :=
    congrArg (fun i ↦ i.hom.hom.hom) (A.torsionTowerBaseChangeIso_app p s v)
  have key : (((A.torsionTowerBaseChangeIso p s).hom.app v).hom.hom ≫
      ((CommGrp.torsionTowerMap e.hom p).app v).hom.hom) ≫ torsionι D ((p : ℤ) ^ v) =
        (Over.pullback s).map (torsionι A ((p : ℤ) ^ v)) ≫ e.hom.hom.hom.hom := by
    rw [hb, CommGrp.torsionTowerMap_app]
    exact hι
  rw [ofTorsionBaseChangeIso, isoMk_hom_level, FiniteFlatCommGroupScheme.isoMk_hom]
  exact (Grp.comp_hom_hom _ _ =≫ _).trans ((Category.assoc _ _ _).trans (_ ≫= key))

end OfTorsion

end TauCeti.AlgebraicGeometry.BarsottiTate
