/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Basic

/-!
# Homomorphisms of Barsotti–Tate groups

A homomorphism `G ⟶ H` of Barsotti–Tate groups of height `h` over `S` is a family of
homomorphisms of group schemes `Gᵥ ⟶ Hᵥ` compatible with the transitions. An isomorphism is thus a
compatible system of isomorphisms of the finite levels.

A homomorphism `A ⟶ B` of commutative group schemes restricts to a homomorphism
`A[p^∞] ⟶ B[p^∞]`, and formation of `A[p^∞]` commutes with base change.

## Main definitions

* `TauCeti.AlgebraicGeometry.BarsottiTate.Hom`: homomorphisms of Barsotti–Tate groups, the
  morphisms of the category `BarsottiTate S p h`.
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

/-! ### The category of Barsotti–Tate groups -/

/-- **A homomorphism of Barsotti–Tate groups** `G ⟶ H`: homomorphisms `Gᵥ ⟶ Hᵥ` of the levels,
compatible with the transitions. -/
@[ext]
structure Hom (G H : BarsottiTate S p h) where
  /-- The homomorphism `Gᵥ ⟶ Hᵥ` on the levels. -/
  level (v : ℕ) : G.level v ⟶ H.level v
  /-- The homomorphisms on the levels are compatible with the transitions. -/
  transition_comp_level (v : ℕ) :
    G.transition v ≫ level (v + 1) = level v ≫ H.transition v

/-- Barsotti–Tate groups of height `h` over `S` form a category, with levelwise composition. -/
noncomputable instance : Category (BarsottiTate S p h) where
  Hom := Hom
  id G := { level v := 𝟙 _, transition_comp_level v := by simp }
  comp f g :=
    { level v := f.level v ≫ g.level v
      transition_comp_level v := by
        rw [← Category.assoc, f.transition_comp_level, Category.assoc, g.transition_comp_level,
          Category.assoc] }

variable {G H K : BarsottiTate S p h}

/-- Homomorphisms of Barsotti–Tate groups are determined by their values on the levels. -/
@[ext]
theorem hom_ext {f g : G ⟶ H} (hfg : ∀ v, f.level v = g.level v) : f = g :=
  Hom.ext (funext hfg)

/-- Homomorphisms of Barsotti–Tate groups are compatible with the transitions. -/
@[reassoc]
theorem transition_comp_level (f : G ⟶ H) (v : ℕ) :
    G.transition v ≫ f.level (v + 1) = f.level v ≫ H.transition v :=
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
theorem mulP_comp_level (f : G ⟶ H) (v : ℕ) :
    G.mulP v ≫ f.level v = f.level (v + 1) ≫ H.mulP v := by
  rw [← cancel_mono (H.transition v), Category.assoc, Category.assoc, ← transition_comp_level]
  ext1
  apply Grp.hom_ext
  simp only [FiniteFlatCommGroupScheme.comp_hom, Grp.comp_hom_hom,
    mulP_hom_hom_hom_transition, mulP_hom_hom_hom_transition_assoc, GrpObj.zpow_comp,
    GrpObj.comp_zpow, Category.id_comp, Category.comp_id]

/-! ### Base change -/

/-- **Base change of Barsotti–Tate groups**, as a functor. The object map is exposed so that
homomorphisms between base changes have their usual types. -/
@[expose]
noncomputable def baseChangeFunctor {T : Scheme.{u}} (s : T ⟶ S) :
    BarsottiTate S p h ⥤ BarsottiTate T p h where
  obj G := G.baseChange s
  map f :=
    { level v := (FiniteFlatCommGroupScheme.baseChangeFunctor s).map (f.level v)
      transition_comp_level v :=
        ((FiniteFlatCommGroupScheme.baseChangeFunctor s).map_comp _ _).symm.trans <|
          (congrArg (FiniteFlatCommGroupScheme.baseChangeFunctor s).map
            (transition_comp_level f v)).trans
              ((FiniteFlatCommGroupScheme.baseChangeFunctor s).map_comp _ _) }
  map_id G := hom_ext fun v ↦ (FiniteFlatCommGroupScheme.baseChangeFunctor s).map_id (G.level v)
  map_comp f g := hom_ext fun v ↦
    (FiniteFlatCommGroupScheme.baseChangeFunctor s).map_comp (f.level v) (g.level v)

/-- The base-change functor sends `G` to its base change. -/
@[simp]
theorem baseChangeFunctor_obj {T : Scheme.{u}} (s : T ⟶ S) (G : BarsottiTate S p h) :
    (baseChangeFunctor s).obj G = G.baseChange s :=
  (rfl)

/-- The base change of a homomorphism of Barsotti–Tate groups is given levelwise. -/
@[simp]
theorem baseChangeFunctor_map_level {T : Scheme.{u}} (s : T ⟶ S) (f : G ⟶ H) (v : ℕ) :
    Hom.level ((baseChangeFunctor s).map f) v =
      (FiniteFlatCommGroupScheme.baseChangeFunctor s).map (f.level v) :=
  (rfl)

/-! ### Functoriality of the Barsotti–Tate group of `p`-power torsion -/

/-- A commutative square stays commutative when the source of its horizontal arrows is replaced by
an equal arrow. -/
private theorem eqToHom_comp_comp_eqToHom_comp {C : Type*} [Category* C] {X X' Y Y' Z W : C}
    (hX : X = X') (hY : Y = Y') {t : X' ⟶ Y'} {f : X' ⟶ Z} {g : Y' ⟶ W} {d : Z ⟶ W}
    (w : t ≫ g = f ≫ d) :
    (eqToHom hX ≫ t ≫ eqToHom hY.symm) ≫ eqToHom hY ≫ g = (eqToHom hX ≫ f) ≫ d := by
  subst hX hY
  simpa using w

/-- The underlying morphism of a homomorphism of group schemes precomposed with an equality of
group schemes. -/
private theorem eqToHom_comp_hom_hom_comp {P P' Q : Grp (Over S)} {Z : Over S} (hP : P = P')
    {a : P' ⟶ Q} {i : Q.X ⟶ Z} {r : P'.X ⟶ Z} (w : a.hom.hom ≫ i = r) :
    (eqToHom hP ≫ a).hom.hom ≫ i = (eqToHom hP).hom.hom ≫ r := by
  subst hP
  simpa using w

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
  (hA : ∀ v s, ((A.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v))
  (hB : ∀ v s, ((B.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v))
  (hC : ∀ v s, ((C.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v))

/-- **The homomorphism `A[p^∞] ⟶ B[p^∞]`** induced by a homomorphism `f : A ⟶ B` of commutative
group schemes, given on the levels by the restrictions `A[p ^ v] ⟶ B[p ^ v]` of `f`. -/
noncomputable def ofTorsionMap (f : A ⟶ B) : ofTorsion A p h hA ⟶ ofTorsion B p h hB where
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
theorem ofTorsionMap_id : ofTorsionMap hA hA (𝟙 A) = 𝟙 (ofTorsion A p h hA) :=
  hom_ext fun v ↦ FiniteFlatCommGroupScheme.hom_ext _ _ <|
    congrArg (NatTrans.app · v) (CommGrp.torsionTowerMap_id A p)

/-- The homomorphism of Barsotti–Tate groups induced by a composite is the composite of the induced
homomorphisms. -/
@[reassoc]
theorem ofTorsionMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    ofTorsionMap hA hC (f ≫ g) = ofTorsionMap hA hB f ≫ ofTorsionMap hB hC g :=
  hom_ext fun v ↦ FiniteFlatCommGroupScheme.hom_ext _ _ <|
    congrArg (NatTrans.app · v) (CommGrp.torsionTowerMap_comp f g p)

variable {T : Scheme.{u}} (s : T ⟶ S) {D : CommGrp (Over T)}
  [∀ v, IsFinite ((D.torsionTower p).obj v).X.hom]
  [∀ v, Flat ((D.torsionTower p).obj v).X.hom]
  [∀ v, LocallyOfFinitePresentation ((D.torsionTower p).obj v).X.hom]
  (hD : ∀ v t, ((D.torsionTower p).obj v).X.hom.finrank t = p ^ (h * v))

/-- **Formation of `A[p^∞]` commutes with base change.** If `D` is a base change of `A` along
`s : T ⟶ S`, then the base change of `A[p^∞]` is `D[p^∞]`. -/
noncomputable def ofTorsionBaseChangeIso (e : (Over.pullback s).mapCommGrp.obj A ≅ D) :
    (ofTorsion A p h hA).baseChange s ≅ ofTorsion D p h hD :=
  isoMk (fun v ↦ FiniteFlatCommGroupScheme.isoMk
      (eqToIso (((ofTorsion A p h hA).level v).grpMk_baseChange s) ≪≫
        ((A.torsionTowerBaseChangeIso p s).app v ≪≫
          (CommGrp.torsionTowerMapIso e p).app v))) fun v ↦ by
    -- the base-changed transition is the base change of the transition of the torsion tower, up to
    -- the identifications `grpMk_baseChange` of the levels
    rw [FiniteFlatCommGroupScheme.isoMk_hom, FiniteFlatCommGroupScheme.isoMk_hom]
    exact FiniteFlatCommGroupScheme.hom_ext _ _ <| eqToHom_comp_comp_eqToHom_comp
      (((ofTorsion A p h hA).level v).grpMk_baseChange s)
      (((ofTorsion A p h hA).level (v + 1)).grpMk_baseChange s)
      ((A.torsionTowerBaseChangeIso p s ≪≫
        CommGrp.torsionTowerMapIso e p).hom.naturality
        (homOfLE (Nat.le_succ v)))

/-- The comparison of `A[p^∞]` with the Barsotti–Tate group of a base change `D` of `A` is
compatible with the inclusions of the torsion subgroups into `A` and `D`. -/
@[reassoc, simp]
theorem ofTorsionBaseChangeIso_hom_level_torsionι (e : (Over.pullback s).mapCommGrp.obj A ≅ D)
    (v : ℕ) :
    ((ofTorsionBaseChangeIso hA s hD e).hom.level v).hom.hom.hom ≫ torsionι D ((p : ℤ) ^ v) =
      (eqToHom (((ofTorsion A p h hA).level v).grpMk_baseChange s)).hom.hom ≫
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
      ((CommGrp.torsionTowerMapIso e p).hom.app v).hom.hom) ≫ torsionι D ((p : ℤ) ^ v) =
        (Over.pullback s).map (torsionι A ((p : ℤ) ^ v)) ≫ e.hom.hom.hom.hom := by
    rw [hb, CommGrp.torsionTowerMapIso_hom, CommGrp.torsionTowerMap_app]
    exact hι
  rw [ofTorsionBaseChangeIso, isoMk_hom_level, FiniteFlatCommGroupScheme.isoMk_hom]
  exact eqToHom_comp_hom_hom_comp (((ofTorsion A p h hA).level v).grpMk_baseChange s) key

end OfTorsion

end TauCeti.AlgebraicGeometry.BarsottiTate
