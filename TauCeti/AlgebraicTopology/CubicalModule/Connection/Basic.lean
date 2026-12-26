/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CubicalModule.Normalized
public import TauCeti.AlgebraicTopology.SimplicialObject.FaceDegeneracyData

/-!
# Connections on cubical modules

A **connection** on a cubical module `A` is a family of extra degeneracies
`Γᵢ : A.X (n + 1) → A.X (n + 2)`, thought of as the pullbacks along the maps of cubes replacing the
adjacent coordinates `x, y` in positions `i, i + 1` by a single coordinate `x ∘ y`, for an
associative operation `∘` on the interval with unit `0` and absorbing element `∞`. For the cubical
cycles on `Y × □ⁿ`, `□ = ℙ¹ ∖ {1}`, this operation is `x + y - x y` in the affine coordinate with
`0 ↦ 0` and `∞ ↦ 1`. Accordingly the faces of `Γᵢ x` at `0` in the coordinates `i` and `i + 1` are
`x`, and its faces at `∞` in these coordinates are the degenerate cube `sᵢ (∂ᵢ^∞ x)`.

On normalized cubes, whose faces at `∞` vanish, the connection maps are honest degeneracies for the
faces at `0`: the normalized cubes of positive dimension form a simplicial module, with
`(n + 1)`-cubes as `n`-simplices, with the faces `∂ᵢ⁰` and with degeneracies `Γᵢ`. This makes the
Dold–Kan theory of simplicial modules available for cubical modules with connection.

## Main definitions

* `TauCeti.CubicalModule.Connection`: a connection on a cubical module.
* `TauCeti.CubicalModule.Connection.normalizedSimplicialModule`: the simplicial module of
  normalized cubes of positive dimension.
* `TauCeti.CubicalModule.Connection.normalizedSimplicialModuleMap`: the map of simplicial modules
  induced by a morphism of cubical modules compatible with the connections.

## Implementation notes

The axioms are those relating the connection maps to the faces and to each other. The interchange
law `TauCeti.CubicalModule.Connection.conn_comp_conn`, which expresses the associativity of the
operation on coordinates, is what makes the normalized cubes a simplicial module. The compatibility
of connection maps with the degeneracies, which also holds for pullbacks along maps of cubes, is
not part of the structure, since passing to normalized cubes does not use it.

## References

* J. I. Burgos Gil and E. Feliu, *Higher arithmetic Chow groups*, Comment. Math. Helv. 87 (2012),
  521–587; arXiv:0907.5169, Proposition 1.20.
* R. Brown and P. J. Higgins, *On the algebra of cubes*, J. Pure Appl. Algebra 21 (1981), 233–260.
-/

public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe v u

namespace TauCeti.CubicalModule

variable {R : Type u} [Ring R]

/-- A **connection** on a cubical module: extra degeneracies `conn i : X (n + 1) → X (n + 2)`,
modelled on the pullback along the map of cubes combining the coordinates `i` and `i + 1` by an
associative operation with unit `0` and absorbing element `∞`. -/
@[ext]
structure Connection (A : CubicalModule.{v} R) where
  /-- The connection map combining the coordinates `i` and `i + 1`. -/
  conn {n : ℕ} (i : Fin (n + 1)) : A.X (n + 1) →ₗ[R] A.X (n + 2)
  /-- The face at `0` in the first combined coordinate recovers the cube. -/
  face_castSucc_false_comp_conn {n : ℕ} (i : Fin (n + 1)) :
    A.face i.castSucc false ∘ₗ conn i = .id
  /-- The face at `0` in the second combined coordinate recovers the cube. -/
  face_succ_false_comp_conn {n : ℕ} (i : Fin (n + 1)) : A.face i.succ false ∘ₗ conn i = .id
  /-- The face at `∞` in the first combined coordinate is degenerate. -/
  face_castSucc_true_comp_conn {n : ℕ} (i : Fin (n + 1)) :
    A.face i.castSucc true ∘ₗ conn i = A.degen i ∘ₗ A.face i true
  /-- The face at `∞` in the second combined coordinate is degenerate. -/
  face_succ_true_comp_conn {n : ℕ} (i : Fin (n + 1)) :
    A.face i.succ true ∘ₗ conn i = A.degen i ∘ₗ A.face i true
  /-- The faces in the coordinates before the combined ones commute with the connection map. -/
  face_comp_conn_of_le {n : ℕ} {j : Fin (n + 2)} {i : Fin (n + 1)} (h : j ≤ i.castSucc)
    (ε : Bool) : A.face j.castSucc ε ∘ₗ conn i.succ = conn i ∘ₗ A.face j ε
  /-- The faces in the coordinates after the combined ones commute with the connection map. -/
  face_comp_conn_of_lt {n : ℕ} {j : Fin (n + 2)} {i : Fin (n + 1)} (h : i.castSucc < j)
    (ε : Bool) : A.face j.succ ε ∘ₗ conn i.castSucc = conn i ∘ₗ A.face j ε
  /-- Connection maps commute with each other, up to reindexing. For `i = j` this is the
  associativity of the operation on coordinates. -/
  conn_comp_conn {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    conn i.castSucc ∘ₗ conn j = conn j.succ ∘ₗ conn i

namespace Connection

variable {A : CubicalModule.{v} R} (c : A.Connection)

@[simp]
theorem face_castSucc_false_conn {n : ℕ} (i : Fin (n + 1)) (x : A.X (n + 1)) :
    A.face i.castSucc false (c.conn i x) = x :=
  congr($(c.face_castSucc_false_comp_conn i) x)

@[simp]
theorem face_succ_false_conn {n : ℕ} (i : Fin (n + 1)) (x : A.X (n + 1)) :
    A.face i.succ false (c.conn i x) = x :=
  congr($(c.face_succ_false_comp_conn i) x)

@[simp]
theorem face_castSucc_true_conn {n : ℕ} (i : Fin (n + 1)) (x : A.X (n + 1)) :
    A.face i.castSucc true (c.conn i x) = A.degen i (A.face i true x) :=
  congr($(c.face_castSucc_true_comp_conn i) x)

@[simp]
theorem face_succ_true_conn {n : ℕ} (i : Fin (n + 1)) (x : A.X (n + 1)) :
    A.face i.succ true (c.conn i x) = A.degen i (A.face i true x) :=
  congr($(c.face_succ_true_comp_conn i) x)

theorem face_castSucc_conn_succ_of_le {n : ℕ} {j : Fin (n + 2)} {i : Fin (n + 1)}
    (h : j ≤ i.castSucc) (ε : Bool) (x : A.X (n + 2)) :
    A.face j.castSucc ε (c.conn i.succ x) = c.conn i (A.face j ε x) :=
  congr($(c.face_comp_conn_of_le h ε) x)

theorem face_succ_conn_castSucc_of_lt {n : ℕ} {j : Fin (n + 2)} {i : Fin (n + 1)}
    (h : i.castSucc < j) (ε : Bool) (x : A.X (n + 2)) :
    A.face j.succ ε (c.conn i.castSucc x) = c.conn i (A.face j ε x) :=
  congr($(c.face_comp_conn_of_lt h ε) x)

theorem conn_conn {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (x : A.X (n + 1)) :
    c.conn i.castSucc (c.conn j x) = c.conn j.succ (c.conn i x) :=
  congr($(c.conn_comp_conn h) x)

/-- The connection maps preserve normalized cubes. -/
theorem conn_mem_normalized {n : ℕ} (i : Fin (n + 1)) {x : A.X (n + 1)}
    (hx : x ∈ A.normalized (n + 1)) : c.conn i x ∈ A.normalized (n + 2) := by
  rw [mem_normalized_succ_iff] at hx ⊢
  intro k
  obtain rfl | hk := eq_or_ne k i.castSucc
  · simp [hx]
  obtain rfl | hk' := eq_or_ne k i.succ
  · simp [hx]
  cases n with
  | zero => fin_cases i; fin_cases k <;> simp_all
  | succ n =>
    obtain hlt | hlt := lt_or_gt_of_ne hk
    · -- The coordinate `k` comes before the combined ones.
      obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (i := i) (by rintro rfl; simp at hlt)
      obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
      rw [c.face_castSucc_conn_succ_of_le (by simpa [Fin.lt_def, Fin.le_def, Nat.lt_succ_iff]
        using hlt), hx, map_zero]
    · -- The coordinate `k` comes after the combined ones.
      have hlt' : i.succ < k := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 hlt) (Ne.symm hk')
      obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt)
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last
        (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.1 hlt'))
      rw [c.face_succ_conn_castSucc_of_lt (Fin.succ_lt_succ_iff.1 hlt'), hx, map_zero]

/-! ### The simplicial module of normalized cubes -/

/-- The faces `∂ᵢ⁰` and the connection maps on normalized cubes of positive dimension satisfy the
simplicial identities. -/
@[expose] def normalizedFaceDegeneracyData :
    SimplicialObject.FaceDegeneracyData (ModuleCat.{v} R) where
  obj n := ModuleCat.of R (A.normalized (n + 1))
  δ i := ModuleCat.ofHom <|
    (A.face i false).restrict fun _ hx ↦ A.face_mem_normalized hx i false
  σ i := ModuleCat.ofHom <| (c.conn i).restrict fun _ hx ↦ c.conn_mem_normalized i hx
  δ_comp_δ {n i j} H := by
    ext x : 3
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.restrict_apply]
    rw [A.face_face j.succ i, Fin.predAbove_succ_of_le _ _ H, Fin.succAbove_succ_of_le _ _ H]
  δ_comp_σ_of_le H := by
    ext x : 3
    exact c.face_castSucc_conn_succ_of_le H false x.val
  δ_comp_σ_self i := by
    ext x : 3
    exact c.face_castSucc_false_conn i x.val
  δ_comp_σ_succ i := by
    ext x : 3
    exact c.face_succ_false_conn i x.val
  δ_comp_σ_of_gt H := by
    ext x : 3
    exact c.face_succ_conn_castSucc_of_lt H false x.val
  σ_comp_σ H := by
    ext x : 3
    exact c.conn_conn H x.val

/-- The **simplicial module of normalized cubes** of a cubical module with connection. Its
`n`-simplices are the normalized `(n + 1)`-cubes, its faces are the faces at `0` and its
degeneracies are the connection maps. -/
@[expose] def normalizedSimplicialModule : SimplicialObject (ModuleCat.{v} R) :=
  c.normalizedFaceDegeneracyData.toSimplicialObject

@[simp]
theorem normalizedSimplicialModule_obj (n : ℕ) :
    c.normalizedSimplicialModule _⦋n⦌ = ModuleCat.of R (A.normalized (n + 1)) :=
  (rfl)

@[simp]
theorem normalizedSimplicialModule_δ_apply {n : ℕ} (i : Fin (n + 2)) (x : A.normalized (n + 2)) :
    c.normalizedSimplicialModule.δ i x =
      (⟨A.face i false x, A.face_mem_normalized x.property i false⟩ : A.normalized (n + 1)) :=
  congr((ModuleCat.Hom.hom $(c.normalizedFaceDegeneracyData.toSimplicialObject_δ i)) x)

@[simp]
theorem normalizedSimplicialModule_σ_apply {n : ℕ} (i : Fin (n + 1)) (x : A.normalized (n + 1)) :
    c.normalizedSimplicialModule.σ i x =
      (⟨c.conn i x, c.conn_mem_normalized i x.property⟩ : A.normalized (n + 2)) :=
  congr((ModuleCat.Hom.hom $(c.normalizedFaceDegeneracyData.toSimplicialObject_σ i)) x)

section Map

variable {B : CubicalModule.{v} R} {c} {c' : B.Connection} (φ : A ⟶ B)
  (hφ : ∀ {n : ℕ} (i : Fin (n + 1)) (x : A.X (n + 1)),
    c'.conn i (φ.f (n + 1) x) = φ.f (n + 2) (c.conn i x))

/-- The restriction of a morphism of cubical modules to the normalized `(n + 1)`-cubes, as a
morphism between the `n`-simplices of the simplicial modules of normalized cubes. -/
private def normalizedSimplicialModuleMapApp (c : A.Connection) (c' : B.Connection) (φ : A ⟶ B)
    (n : ℕ) : c.normalizedSimplicialModule _⦋n⦌ ⟶ c'.normalizedSimplicialModule _⦋n⦌ :=
  ModuleCat.ofHom <| (φ.f (n + 1)).restrict fun _ hx ↦ φ.f_mem_normalized hx

private theorem δ_comp_normalizedSimplicialModuleMapApp {n : ℕ} (i : Fin (n + 2)) :
    c.normalizedSimplicialModule.δ i ≫ normalizedSimplicialModuleMapApp c c' φ n =
      normalizedSimplicialModuleMapApp c c' φ (n + 1) ≫ c'.normalizedSimplicialModule.δ i := by
  ext x
  refine (congrArg ((φ.f (n + 1)).restrict fun _ hx ↦ φ.f_mem_normalized hx)
    (c.normalizedSimplicialModule_δ_apply i x)).trans ?_
  refine Eq.trans (Subtype.ext ?_) (c'.normalizedSimplicialModule_δ_apply i _).symm
  exact (φ.face_f i false x.val).symm

include hφ in
private theorem σ_comp_normalizedSimplicialModuleMapApp {n : ℕ} (i : Fin (n + 1)) :
    c.normalizedSimplicialModule.σ i ≫ normalizedSimplicialModuleMapApp c c' φ (n + 1) =
      normalizedSimplicialModuleMapApp c c' φ n ≫ c'.normalizedSimplicialModule.σ i := by
  ext x
  refine (congrArg ((φ.f (n + 2)).restrict fun _ hx ↦ φ.f_mem_normalized hx)
    (c.normalizedSimplicialModule_σ_apply i x)).trans ?_
  refine Eq.trans (Subtype.ext ?_) (c'.normalizedSimplicialModule_σ_apply i _).symm
  exact (hφ i x.val).symm

/-- A morphism of cubical modules commuting with the connection maps induces a **map of simplicial
modules** of normalized cubes. -/
def normalizedSimplicialModuleMap :
    c.normalizedSimplicialModule ⟶ c'.normalizedSimplicialModule :=
  SimplicialObject.homOfFaceDegeneracy (normalizedSimplicialModuleMapApp c c' φ)
    (δ_comp_normalizedSimplicialModuleMapApp φ) (σ_comp_normalizedSimplicialModuleMapApp φ hφ)

@[simp]
theorem normalizedSimplicialModuleMap_app_apply (n : ℕ) (x : A.normalized (n + 1)) :
    (normalizedSimplicialModuleMap φ hφ).app (Opposite.op ⦋n⦌) x =
      (⟨φ.f (n + 1) x, φ.f_mem_normalized x.property⟩ : B.normalized (n + 1)) := by
  rw [normalizedSimplicialModuleMap, SimplicialObject.homOfFaceDegeneracy_app _ _
    (σ_comp_normalizedSimplicialModuleMapApp φ hφ), normalizedSimplicialModuleMapApp]
  exact LinearMap.restrict_apply _ x

end Map

end Connection

end TauCeti.CubicalModule
