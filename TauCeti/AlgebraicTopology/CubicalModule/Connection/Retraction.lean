/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import TauCeti.AlgebraicTopology.CubicalModule.Connection.Basic
public import TauCeti.AlgebraicTopology.CubicalModule.Refined
import TauCeti.AlgebraicTopology.DoldKan.HomotopyEquivalence
import TauCeti.AlgebraicTopology.DoldKan.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.OfHom

/-!
# The refined normalized complex computes the homology of a cubical module with connection

For a cubical module `A` with a connection, the inclusion of the refined normalized complex `R`
(cubes all of whose faces vanish except possibly `∂₀⁰`) into the normalized complex `N` (cubes all
of whose faces at `∞` vanish) is a homotopy equivalence, over any ring and without denominators.
More precisely, there are a retraction `r : N ⟶ R` with `r ∘ ι = 1` and an operator `h` of degree
`1` on `N` with `ι ∘ r - 1 = ∂ h + h ∂`, both natural for the morphisms of cubical modules commuting
with the connections. In particular every normalized cycle of positive dimension is homologous to
one all of whose faces vanish. For the cubical cycles computing Bloch's higher Chow groups, this
represents classes by cycles on `Y × □ⁿ` whose intersection with every face is zero as a cycle.

The normalized cubes of positive dimension form a simplicial module
(`TauCeti.CubicalModule.Connection.normalizedSimplicialModule`) with the `(n + 1)`-cubes as
`n`-simplices. Its alternating face map complex is `N` in positive degrees, and its normalized Moore
complex is `R` in positive degrees, so `r` and `h` are given there by the Dold–Kan projector
`AlgebraicTopology.DoldKan.PInfty` and its homotopy to the identity. In degree `0` they are the
identity and zero.

## Main definitions

* `TauCeti.CubicalModule.Connection.refineCube`: the projector of the normalized cubes onto the
  refined cubes.
* `TauCeti.CubicalModule.Connection.refineHomotopy`: the homotopy operator `h`.
* `TauCeti.CubicalModule.Connection.refinedComplexRetraction`: the retraction `r`.
* `TauCeti.CubicalModule.Connection.refinedHomotopyEquiv`: the homotopy equivalence between the
  refined and the normalized complex.

## Main results

* `TauCeti.CubicalModule.Connection.normalizedBoundary_refineHomotopy_add`: `∂ h + h ∂ = r - 1`.
* `TauCeti.CubicalModule.Connection.coe_refineCube_two_apply`: on squares, `r x = x - Γ₀ (∂₁⁰ x)`.
* `exists_forall_face_eq_zero_and_boundary_eq_sub_of_boundary_eq_zero`, in the namespace
  `TauCeti.CubicalModule.Connection`: every normalized cycle of positive dimension is homologous to
  one all of whose faces vanish.
* `TauCeti.CubicalModule.Connection.coe_refineCube_naturality`,
  `TauCeti.CubicalModule.Connection.coe_refineHomotopy_naturality`: naturality of `r` and `h`; as
  statements about complexes, `TauCeti.CubicalModule.Connection.refinedComplexRetraction_naturality`
  and `TauCeti.CubicalModule.Connection.refinedComplexHomotopy_hom_naturality`.

## References

* J. I. Burgos Gil and E. Feliu, *Higher arithmetic Chow groups*, Comment. Math. Helv. 87 (2012),
  521–587; arXiv:0907.5169, Definition 1.18 and Proposition 1.20.
* M. Levine, *Bloch's higher Chow groups revisited*, Astérisque 226 (1994), 235–320.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology
open AlgebraicTopology.DoldKan (PInfty PInfty_f_0 PInfty_f_one PInfty_f_naturality
  homotopyPInftyToId homotopyPInftyToId_hom_naturality)
open scoped Simplicial

universe v u

namespace TauCeti.CubicalModule.Connection

variable {R : Type u} [Ring R] {A : CubicalModule.{v} R} (c : A.Connection)

/-- The differential of the alternating face map complex of the simplicial module of normalized
cubes is the cubical boundary. -/
theorem alternatingFaceMapComplex_d_apply (n : ℕ) (x : A.normalized (n + 2)) :
    ((alternatingFaceMapComplex (ModuleCat R)).obj c.normalizedSimplicialModule).d (n + 1) n x =
      A.normalizedBoundary (n + 1) x := by
  refine (SimplicialObject.alternatingFaceMapComplex_d_apply c.normalizedSimplicialModule x).trans
    (Subtype.ext (p := (· ∈ A.normalized (n + 1))) ?_)
  rw [coe_normalizedBoundary_apply, A.boundary_apply_of_mem_normalized x.property]
  refine (map_sum (A.normalized (n + 1)).subtype _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (map_zsmul (A.normalized (n + 1)).subtype _ _).trans ?_
  exact congrArg (fun y : A.normalized (n + 1) ↦ (-1 : ℤ) ^ (i : ℕ) • (y : A.X (n + 1)))
    (c.normalizedSimplicialModule_δ_apply i x)

/-! ### The projector onto refined cubes -/

/-- The **projector onto the refined cubes**, an endomorphism of the normalized `n`-cubes: the
identity in degree `0`, and in degree `n + 1` the Dold–Kan projector of the simplicial module of
normalized cubes. -/
def refineCube : (n : ℕ) → Module.End R (A.normalized n)
  | 0 => 1
  | n + 1 => ((PInfty (X := c.normalizedSimplicialModule)).f n).hom

/-- The **homotopy** from the projector onto the refined cubes to the identity: zero in degree `0`,
and in degree `n + 1` the Dold–Kan homotopy of the simplicial module of normalized cubes. -/
def refineHomotopy : (n : ℕ) → A.normalized n →ₗ[R] A.normalized (n + 1)
  | 0 => 0
  | n + 1 => ((homotopyPInftyToId c.normalizedSimplicialModule).hom n (n + 1)).hom

/-- In degree `n + 1`, the projector onto the refined cubes is the Dold–Kan projector `PInfty` of
the simplicial module of normalized cubes in degree `n`. -/
theorem refineCube_succ (n : ℕ) :
    c.refineCube (n + 1) = ((PInfty (X := c.normalizedSimplicialModule)).f n).hom :=
  (rfl)

/-- In degree `n + 1`, the homotopy is the Dold–Kan homotopy from `PInfty` to the identity of the
simplicial module of normalized cubes in degree `n`. -/
theorem refineHomotopy_succ (n : ℕ) :
    c.refineHomotopy (n + 1) =
      ((homotopyPInftyToId c.normalizedSimplicialModule).hom n (n + 1)).hom :=
  (rfl)

@[simp]
theorem refineCube_zero : c.refineCube 0 = 1 :=
  (rfl)

@[simp]
theorem refineHomotopy_zero : c.refineHomotopy 0 = 0 :=
  (rfl)

@[simp]
theorem refineCube_one : c.refineCube 1 = 1 :=
  congrArg ModuleCat.Hom.hom (PInfty_f_0 (X := c.normalizedSimplicialModule))

/-- On a normalized square, the projector subtracts the connection applied to the face at `0` in
the second coordinate. -/
theorem coe_refineCube_two_apply (x : A.normalized 2) :
    (c.refineCube 2 x : A.X 2) =
      (x : A.X 2) - c.conn (n := 0) 0 (A.face (n := 1) 1 false x) := by
  have h : c.refineCube 2 x =
      x - (show A.normalized 2 from
        c.normalizedSimplicialModule.σ 0 (c.normalizedSimplicialModule.δ 1 x)) :=
    congr((ModuleCat.Hom.hom $(PInfty_f_one c.normalizedSimplicialModule)) x)
  rw [h, normalizedSimplicialModule_δ_apply, normalizedSimplicialModule_σ_apply]
  exact AddSubgroupClass.coe_sub _ _

/-- The projector lands in the refined cubes. -/
theorem refineCube_mem_refined (n : ℕ) (x : A.normalized n) :
    (c.refineCube n x : A.X n) ∈ A.refined n := by
  cases n with
  | zero => simp
  | succ n =>
    refine A.mem_refined_succ_iff.2 ⟨(c.refineCube _ x).property, fun i ↦ ?_⟩
    cases n with
    | zero => exact i.elim0
    | succ n =>
      exact congrArg Subtype.val ((c.normalizedSimplicialModule_δ_apply i.succ _).symm.trans
        (SimplicialObject.δ_succ_PInfty_f_apply c.normalizedSimplicialModule x i))

/-- The projector fixes the refined cubes. -/
theorem refineCube_eq_self {n : ℕ} {x : A.normalized n} (hx : (x : A.X n) ∈ A.refined n) :
    c.refineCube n x = x := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    refine SimplicialObject.PInfty_f_apply_of_δ_succ_eq_zero c.normalizedSimplicialModule
      fun i ↦ (c.normalizedSimplicialModule_δ_apply i.succ x).trans (Subtype.ext ?_)
    exact (A.mem_refined_succ_iff.1 hx).2 i

@[simp]
theorem refineCube_refineCube (n : ℕ) (x : A.normalized n) :
    c.refineCube n (c.refineCube n x) = c.refineCube n x :=
  c.refineCube_eq_self (c.refineCube_mem_refined n x)

/-- The image of the projector is the refined cubes. -/
theorem range_refineCube (n : ℕ) :
    LinearMap.range (c.refineCube n) = (A.refined n).comap (A.normalized n).subtype := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, c.refineCube_eq_self hx⟩⟩
  rintro ⟨y, rfl⟩
  exact c.refineCube_mem_refined n y

/-- The projector commutes with the cubical boundary. -/
theorem normalizedBoundary_refineCube (n : ℕ) (x : A.normalized (n + 1)) :
    A.normalizedBoundary n (c.refineCube (n + 1) x) =
      c.refineCube n (A.normalizedBoundary n x) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := HomologicalComplex.Hom.comm_apply (PInfty (X := c.normalizedSimplicialModule))
      (n + 1) n x
    refine (c.alternatingFaceMapComplex_d_apply n _).symm.trans (h.trans ?_)
    exact congrArg (c.refineCube (n + 1)) (c.alternatingFaceMapComplex_d_apply n x)

/-- The homotopy identity `∂ h + h ∂ = r - 1` for the projector `r` onto the refined cubes. -/
theorem normalizedBoundary_refineHomotopy_add (n : ℕ) (x : A.normalized (n + 1)) :
    A.normalizedBoundary (n + 1) (c.refineHomotopy (n + 1) x) +
      c.refineHomotopy n (A.normalizedBoundary n x) = c.refineCube (n + 1) x - x := by
  have h := congr(($((homotopyPInftyToId c.normalizedSimplicialModule).comm n)).hom x)
  rw [eq_sub_iff_add_eq]
  cases n with
  | zero =>
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at h
    rw [refineHomotopy_zero, LinearMap.zero_apply, add_zero]
    refine Eq.trans ?_ h.symm
    exact congrArg (· + x) (c.alternatingFaceMapComplex_d_apply 0 _).symm
  | succ n =>
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
    rw [add_comm (A.normalizedBoundary _ _)]
    refine Eq.trans ?_ h.symm
    exact congrArg (· + x) (congrArg₂ (· + ·)
      (congrArg (c.refineHomotopy (n + 1)) (c.alternatingFaceMapComplex_d_apply n x).symm)
      (c.alternatingFaceMapComplex_d_apply (n + 1) _).symm)

include c in
/-- Every normalized cycle of positive dimension is homologous to a normalized cube **all of whose
faces vanish**, namely its image under the projector onto the refined cubes. -/
theorem exists_forall_face_eq_zero_and_boundary_eq_sub_of_boundary_eq_zero {n : ℕ}
    {x : A.X (n + 1)} (hx : x ∈ A.normalized (n + 1)) (h : A.boundary n x = 0) :
    ∃ y ∈ A.normalized (n + 1), (∀ i ε, A.face i ε y = 0) ∧
      ∃ z ∈ A.normalized (n + 2), A.boundary (n + 1) z = y - x := by
  have hx' : A.normalizedBoundary n ⟨x, hx⟩ = 0 :=
    Subtype.ext ((A.coe_normalizedBoundary_apply n _).trans h)
  refine ⟨c.refineCube (n + 1) ⟨x, hx⟩, Subtype.property _, ?_,
    c.refineHomotopy (n + 1) ⟨x, hx⟩, Subtype.property _, ?_⟩
  · rw [← A.boundary_eq_zero_iff_of_mem_refined (c.refineCube_mem_refined _ _),
      ← coe_normalizedBoundary_apply, normalizedBoundary_refineCube, hx', map_zero,
      ZeroMemClass.coe_zero]
  · have := c.normalizedBoundary_refineHomotopy_add n ⟨x, hx⟩
    rw [hx', map_zero, add_zero] at this
    simpa using congrArg Subtype.val this

/-! ### The homotopy equivalence -/

/-- The **retraction** of the normalized complex onto the refined complex. -/
def refinedComplexRetraction : A.normalizedComplex ⟶ A.refinedComplex :=
  ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom <|
      ((A.normalized n).subtype ∘ₗ c.refineCube n).codRestrict _ (c.refineCube_mem_refined n))
    fun n ↦ by
      rw [refinedComplex_d, normalizedComplex_d]
      exact ModuleCat.ofHom_comp_ofHom_eq_of_comp_eq (LinearMap.ext fun x ↦ Subtype.ext <|
        (A.coe_refinedBoundary_apply n _).trans <|
          (A.coe_normalizedBoundary_apply n _).symm.trans <|
            congrArg Subtype.val (c.normalizedBoundary_refineCube n x))

@[simp]
theorem refinedComplexRetraction_f_apply (n : ℕ) (x : A.normalized n) :
    c.refinedComplexRetraction.f n x =
      (⟨c.refineCube n x, c.refineCube_mem_refined n x⟩ : A.refined n) :=
  (rfl)

/-- The retraction is a left inverse of the inclusion of the refined complex. -/
@[reassoc (attr := simp)]
theorem refinedComplexι_comp_refinedComplexRetraction :
    A.refinedComplexι ≫ c.refinedComplexRetraction = 𝟙 A.refinedComplex := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply]
  refine (congrArg (c.refinedComplexRetraction.f n) (A.refinedComplexι_f_apply n x)).trans ?_
  refine (c.refinedComplexRetraction_f_apply n _).trans (Subtype.ext ?_)
  exact (congrArg Subtype.val (c.refineCube_eq_self
    (x := Submodule.inclusion (A.refined_le_normalized n) x) x.property)).trans
      (Submodule.coe_inclusion _ _)

/-- The retraction followed by the inclusion of the refined complex is the projector onto the
refined cubes. -/
theorem refinedComplexRetraction_comp_refinedComplexι_f_apply (n : ℕ) (x : A.normalized n) :
    (c.refinedComplexRetraction ≫ A.refinedComplexι).f n x = c.refineCube n x :=
  (congrArg (A.refinedComplexι.f n) (c.refinedComplexRetraction_f_apply n x)).trans
    (A.refinedComplexι_f_apply n _)

/-- The homotopy operator `TauCeti.CubicalModule.Connection.refineHomotopy`, as a morphism between
the terms of the normalized complex. -/
private def refineHomotopyHom (n : ℕ) : A.normalizedComplex.X n ⟶ A.normalizedComplex.X (n + 1) :=
  ModuleCat.ofHom (c.refineHomotopy n)

/-- The retraction followed by the inclusion of the refined complex is homotopic to the identity of
the normalized complex, by `TauCeti.CubicalModule.Connection.refineHomotopy`. -/
def refinedComplexHomotopy :
    Homotopy (c.refinedComplexRetraction ≫ A.refinedComplexι) (𝟙 A.normalizedComplex) where
  hom i j := if h : i + 1 = j then
    c.refineHomotopyHom i ≫ eqToHom (congrArg A.normalizedComplex.X h) else 0
  zero _ _ h := dite_eq_right h
  comm n := by
    rw [Homotopy.prevD_chainComplex, dite_eq_left rfl, eqToHom_refl, Category.comp_id]
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, zero_add, normalizedComplex_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      simp only [HomologicalComplex.id_f, ModuleCat.hom_add, ModuleCat.hom_id, refineHomotopyHom,
        LinearMap.add_apply, LinearMap.id_apply]
      have h (x : A.normalized 0) :
          c.refineCube 0 x = A.normalizedBoundary 0 (c.refineHomotopy 0 x) + x := by simp
      -- `ModuleCat.hom_comp` does not rewrite the composite of `ofHom`s: its terms are
      -- `A.normalizedComplex.X _`, equal to `ModuleCat.of R (A.normalized _)` only by unfolding.
      exact (c.refinedComplexRetraction_comp_refinedComplexι_f_apply 0 x).trans (h x)
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        normalizedComplex_d, normalizedComplex_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      simp only [HomologicalComplex.id_f, ModuleCat.hom_add, ModuleCat.hom_id, refineHomotopyHom,
        LinearMap.add_apply, LinearMap.id_apply]
      have h (x : A.normalized (n + 1)) :
          c.refineCube (n + 1) x = c.refineHomotopy n (A.normalizedBoundary n x) +
            A.normalizedBoundary (n + 1) (c.refineHomotopy (n + 1) x) + x := by
        rw [add_comm (c.refineHomotopy n _), normalizedBoundary_refineHomotopy_add,
          sub_add_cancel]
      -- `ModuleCat.hom_comp` does not rewrite the composites of `ofHom`s: their terms are
      -- `A.normalizedComplex.X _`, equal to `ModuleCat.of R (A.normalized _)` only by unfolding.
      exact (c.refinedComplexRetraction_comp_refinedComplexι_f_apply (n + 1) x).trans (h x)

@[simp]
theorem refinedComplexHomotopy_hom_apply (n : ℕ) (x : A.normalized n) :
    c.refinedComplexHomotopy.hom n (n + 1) x = c.refineHomotopy n x := by
  have : c.refinedComplexHomotopy.hom n (n + 1) = c.refineHomotopyHom n :=
    (dite_eq_left rfl).trans (Category.comp_id _)
  rw [this]
  -- The two sides differ only in the module instances on the carrier of `ModuleCat.of`.
  rfl

/-- The inclusion of the refined complex into the normalized complex of a cubical module with
connection is a **homotopy equivalence**. -/
def refinedHomotopyEquiv : HomotopyEquiv A.refinedComplex A.normalizedComplex where
  hom := A.refinedComplexι
  inv := c.refinedComplexRetraction
  homotopyHomInvId := .ofEq c.refinedComplexι_comp_refinedComplexRetraction
  homotopyInvHomId := c.refinedComplexHomotopy

@[simp]
theorem refinedHomotopyEquiv_hom : c.refinedHomotopyEquiv.hom = A.refinedComplexι :=
  (rfl)

@[simp]
theorem refinedHomotopyEquiv_inv : c.refinedHomotopyEquiv.inv = c.refinedComplexRetraction :=
  (rfl)

/-! ### Naturality -/

section Naturality

variable {B : CubicalModule.{v} R} {c} {c' : B.Connection} (φ : A ⟶ B)
  (hφ : ∀ {n : ℕ} (i : Fin (n + 1)) (x : A.X (n + 1)),
    c'.conn i (φ.f (n + 1) x) = φ.f (n + 2) (c.conn i x))
include hφ

/-- The projector onto the refined cubes is natural for the morphisms of cubical modules commuting
with the connections. -/
theorem coe_refineCube_naturality (n : ℕ) (x : A.normalized n) :
    (c'.refineCube n ⟨φ.f n x, φ.f_mem_normalized x.property⟩ : B.X n) =
      φ.f n (c.refineCube n x) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congr((ModuleCat.Hom.hom
      $(PInfty_f_naturality n (normalizedSimplicialModuleMap φ hφ))) x)
    exact congrArg Subtype.val ((congrArg (c'.refineCube (n + 1))
      (normalizedSimplicialModuleMap_app_apply φ hφ n x)).symm.trans
      (h.trans (normalizedSimplicialModuleMap_app_apply φ hφ n _)))

/-- The homotopy from the projector onto the refined cubes to the identity is natural for the
morphisms of cubical modules commuting with the connections. -/
theorem coe_refineHomotopy_naturality (n : ℕ) (x : A.normalized n) :
    (c'.refineHomotopy n ⟨φ.f n x, φ.f_mem_normalized x.property⟩ : B.X (n + 1)) =
      φ.f (n + 1) (c.refineHomotopy n x) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congr((ModuleCat.Hom.hom
      $(homotopyPInftyToId_hom_naturality n (n + 1) (normalizedSimplicialModuleMap φ hφ))) x)
    exact congrArg Subtype.val ((congrArg (c'.refineHomotopy (n + 1))
      (normalizedSimplicialModuleMap_app_apply φ hφ n x)).symm.trans
      (h.trans (normalizedSimplicialModuleMap_app_apply φ hφ (n + 1) _)))

/-- The retraction onto the refined complex is natural for the morphisms of cubical modules
commuting with the connections. -/
theorem refinedComplexRetraction_naturality :
    normalizedComplexFunctor.map φ ≫ c'.refinedComplexRetraction =
      c.refinedComplexRetraction ≫ refinedComplexFunctor.map φ := by
  ext n x
  exact Subtype.ext (coe_refineCube_naturality φ hφ n x)

/-- The homotopy from the retraction followed by the inclusion of the refined complex to the
identity is natural for the morphisms of cubical modules commuting with the connections. -/
@[reassoc]
theorem refinedComplexHomotopy_hom_naturality (m n : ℕ) :
    (normalizedComplexFunctor.map φ).f m ≫ c'.refinedComplexHomotopy.hom m n =
      c.refinedComplexHomotopy.hom m n ≫ (normalizedComplexFunctor.map φ).f n := by
  -- The values of `normalizedComplexFunctor` are the complexes `A.normalizedComplex` only by
  -- unfolding, and so are its terms the modules `A.normalized m`. `rw` and `simp` do not see this,
  -- so in both cases the equalities are composed as terms.
  by_cases hmn : m + 1 = n
  · subst hmn
    refine ModuleCat.hom_ext (LinearMap.ext fun x : A.normalized m ↦ ?_)
    refine (congrArg (c'.refinedComplexHomotopy.hom m (m + 1))
      (normalizedComplexFunctor_map_f_apply φ m x)).trans ?_
    refine (c'.refinedComplexHomotopy_hom_apply m _).trans (Eq.trans (Subtype.ext ?_)
      ((congrArg ((normalizedComplexFunctor.map φ).f (m + 1))
        (c.refinedComplexHomotopy_hom_apply m x)).trans
          (normalizedComplexFunctor_map_f_apply φ (m + 1) _)).symm)
    exact coe_refineHomotopy_naturality φ hφ m x
  · rw [c'.refinedComplexHomotopy.zero m n hmn, c.refinedComplexHomotopy.zero m n hmn]
    exact Limits.comp_zero.trans Limits.zero_comp.symm

end Naturality

end TauCeti.CubicalModule.Connection
