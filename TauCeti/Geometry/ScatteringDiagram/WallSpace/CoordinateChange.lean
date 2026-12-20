/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.WallSpace.RestrictScalars

/-!
# Coordinate changes of directed wall spaces

An algebraic coordinate change identifies the degree groups and tangent monoids, the
positive monoids, the homogeneous Lie pieces and the wall submodules. Normals
transform by the inverse tangent map. The positive degree functions need not
agree: the finite-maximum cutoff modulus of `PositiveDegreeMap.ofInjectiveOn` gives the
maps at finite order, and its modulus is bounded by the identity modulus when the degree
functions agree.

Coordinate changes form a groupoid: identity, inverse and composition satisfy the
expected laws, and each is determined by its three equivalences. A coordinate change
carries the wall submodule of degree `n` and normal `m` onto that of degree
`T_Γ n` and normal `m ∘ T_Λ⁻¹`. Relabelling the tangent directions of a wall space along
an additive equivalence `T_Λ`, with everything else fixed, is the basic example.
The completed equivalence maps the entire wall subgroup onto the transported subgroup.
After coercion to the completed group, successive wall maps agree with the composite
by `coe_wallGroupEquiv_apply` and `completedEquiv_trans`.


## Attribution

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/CoordinateChange.lean` and
`Mei/Geometry/ScatteringDiagram/WallSpace/TangentChange.lean`
in Mei at commit `3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca`. Original copyright and
author credit are retained. The wall-space laws being transported are those of
Leung, Ma and Young, *Refined scattering diagrams and theta functions from asymptotic
analysis of Maurer-Cartan equations*, Definition 1.2.

Source: https://github.com/yuma-mizuno-lean/Mei/tree/3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca/Mei/Geometry/ScatteringDiagram/WallSpace

The graded Lie map, supported-ray equivalence, finite-order ray preservation, and completed BCH
and wall-group isomorphisms are adapted from commit `89e818a8131530bb5a695081c1a5b01653ff6fea`
(Apache 2.0), following Leung–Ma–Young ([arXiv:2208.05750](https://arxiv.org/abs/2208.05750))
and T. Mandel ([arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), §2).
-/

public section

namespace TauCeti.DirectedWallSpaces

variable {Γ Γ' Γ'' Λ Λ' Λ'' R L L' L'' : Type*}
  [AddCommMonoid Γ] [AddCommMonoid Γ'] [AddCommMonoid Γ'']
  [AddCommMonoid Λ] [AddCommMonoid Λ'] [AddCommMonoid Λ''] [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  [LieRing L''] [LieAlgebra R L'']
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ρ'' : Γ'' →+ Λ''}
  {ℒ : Γ → Submodule R L} {ℳ : Γ' → Submodule R L'} {ℋ : Γ'' → Submodule R L''}

/-- An algebraic coordinate change from directed wall spaces `H` with degrees in `d` to
directed wall spaces `H'` with degrees in `e`. The degree functions may differ, but the
allowed monoids, geometric directions, homogeneous pieces and wall submodules are
identified, with normals transforming contravariantly along the tangent equivalence. -/
structure CoordinateChange (d : PositiveDegrees Γ) (e : PositiveDegrees Γ')
    (H : DirectedWallSpaces ρ ℒ) (H' : DirectedWallSpaces ρ' ℳ) where
  /-- The change of degree coordinates. -/
  degreeEquiv : Γ ≃+ Γ'
  /-- The change of tangent coordinates. -/
  tangentEquiv : Λ ≃+ Λ'
  /-- The isomorphism of coefficient Lie algebras. -/
  lieEquiv : L ≃ₗ⁅R⁆ L'
  /-- Allowed degrees are preserved and reflected. -/
  monoid_mem_iff : ∀ n, degreeEquiv n ∈ e.monoid ↔ n ∈ d.monoid
  /-- The degree and tangent equivalences commute with geometric directions. -/
  map_direction : ∀ n, tangentEquiv (ρ n) = ρ' (degreeEquiv n)
  /-- Homogeneous pieces are identified. -/
  piece_mem_iff : ∀ n x, lieEquiv x ∈ ℳ (degreeEquiv n) ↔ x ∈ ℒ n
  /-- Wall spaces are identified, with contravariant transport of normals. -/
  wall_mem_iff : ∀ n m x,
    lieEquiv x ∈ H'.wall (degreeEquiv n) (m.comp tangentEquiv.symm) ↔ x ∈ H.wall n m

namespace CoordinateChange

variable {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {p : PositiveDegrees Γ''}
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ' ℳ}
  {H'' : DirectedWallSpaces ρ'' ℋ}

/-- A coordinate change is determined by its three equivalences. -/
@[ext]
theorem ext {E F : CoordinateChange d e H H'} (hΓ : E.degreeEquiv = F.degreeEquiv)
    (hΛ : E.tangentEquiv = F.tangentEquiv) (hL : E.lieEquiv = F.lieEquiv) : E = F := by
  cases E
  cases F
  congr

/-- Identity coordinates preserve every directed wall space. -/
def refl (d : PositiveDegrees Γ) (H : DirectedWallSpaces ρ ℒ) : CoordinateChange d d H H where
  degreeEquiv := AddEquiv.refl Γ
  tangentEquiv := AddEquiv.refl Λ
  lieEquiv := LieEquiv.refl
  monoid_mem_iff _ := Iff.rfl
  map_direction _ := rfl
  piece_mem_iff _ _ := Iff.rfl
  wall_mem_iff _ _ _ := by simp

/-- Invert the degree, tangent and Lie coordinate maps. -/
def symm (E : CoordinateChange d e H H') : CoordinateChange e d H' H where
  degreeEquiv := E.degreeEquiv.symm
  tangentEquiv := E.tangentEquiv.symm
  lieEquiv := E.lieEquiv.symm
  monoid_mem_iff n := by simpa using (E.monoid_mem_iff (E.degreeEquiv.symm n)).symm
  map_direction n := by
    apply E.tangentEquiv.injective
    simpa using (E.map_direction (E.degreeEquiv.symm n)).symm
  piece_mem_iff n x := by
    simpa using (E.piece_mem_iff (E.degreeEquiv.symm n) (E.lieEquiv.symm x)).symm
  wall_mem_iff n m x := by
    simpa [AddMonoidHom.comp_assoc] using
      (E.wall_mem_iff (E.degreeEquiv.symm n) (m.comp E.tangentEquiv)
        (E.lieEquiv.symm x)).symm

/-- Compose coordinate changes, applying the left one first. -/
def trans (E : CoordinateChange d e H H') (F : CoordinateChange e p H' H'') :
    CoordinateChange d p H H'' where
  degreeEquiv := E.degreeEquiv.trans F.degreeEquiv
  tangentEquiv := E.tangentEquiv.trans F.tangentEquiv
  lieEquiv := E.lieEquiv.trans F.lieEquiv
  monoid_mem_iff n := (F.monoid_mem_iff _).trans (E.monoid_mem_iff n)
  map_direction n := by simp [E.map_direction, F.map_direction]
  piece_mem_iff n x := (F.piece_mem_iff _ _).trans (E.piece_mem_iff n x)
  wall_mem_iff n m x := by
    have hn : m.comp (E.tangentEquiv.trans F.tangentEquiv).symm =
        (m.comp (E.tangentEquiv.symm : Λ' →+ Λ)).comp (F.tangentEquiv.symm : Λ'' →+ Λ') := by
      ext v
      simp
    rw [hn]
    exact (F.wall_mem_iff _ _ _).trans (E.wall_mem_iff n m x)

@[simp]
theorem refl_degreeEquiv : (refl d H).degreeEquiv = AddEquiv.refl Γ := (rfl)

@[simp]
theorem refl_tangentEquiv : (refl d H).tangentEquiv = AddEquiv.refl Λ := (rfl)

@[simp]
theorem refl_lieEquiv : (refl d H).lieEquiv = LieEquiv.refl := (rfl)

@[simp]
theorem symm_degreeEquiv (E : CoordinateChange d e H H') :
    E.symm.degreeEquiv = E.degreeEquiv.symm := (rfl)

@[simp]
theorem symm_tangentEquiv (E : CoordinateChange d e H H') :
    E.symm.tangentEquiv = E.tangentEquiv.symm := (rfl)

@[simp]
theorem symm_lieEquiv (E : CoordinateChange d e H H') :
    E.symm.lieEquiv = E.lieEquiv.symm := (rfl)

@[simp]
theorem trans_degreeEquiv (E : CoordinateChange d e H H') (F : CoordinateChange e p H' H'') :
    (E.trans F).degreeEquiv = E.degreeEquiv.trans F.degreeEquiv := (rfl)

@[simp]
theorem trans_tangentEquiv (E : CoordinateChange d e H H') (F : CoordinateChange e p H' H'') :
    (E.trans F).tangentEquiv = E.tangentEquiv.trans F.tangentEquiv := (rfl)

@[simp]
theorem trans_lieEquiv (E : CoordinateChange d e H H') (F : CoordinateChange e p H' H'') :
    (E.trans F).lieEquiv = E.lieEquiv.trans F.lieEquiv := (rfl)

/-- Inversion twice recovers the coordinate change. -/
@[simp]
theorem symm_symm (E : CoordinateChange d e H H') : E.symm.symm = E := by
  apply ext <;> rfl

/-- Composing on the right with identity coordinates changes nothing. -/
@[simp]
theorem trans_refl (E : CoordinateChange d e H H') : E.trans (refl e H') = E := by
  apply ext <;> rfl

/-- Composing on the left with identity coordinates changes nothing. -/
@[simp]
theorem refl_trans (E : CoordinateChange d e H H') : (refl d H).trans E = E := by
  apply ext <;> rfl

/-- Composition of coordinate changes is associative. -/
theorem trans_assoc {Γ''' Λ''' L''' : Type*} [AddCommMonoid Γ'''] [AddCommMonoid Λ''']
    [LieRing L'''] [LieAlgebra R L'''] {ρ''' : Γ''' →+ Λ'''} {𝒩 : Γ''' → Submodule R L'''}
    {q : PositiveDegrees Γ'''} {H''' : DirectedWallSpaces ρ''' 𝒩}
    (E : CoordinateChange d e H H') (F : CoordinateChange e p H' H'')
    (G : CoordinateChange p q H'' H''') : (E.trans F).trans G = E.trans (F.trans G) := by
  apply ext <;> rfl

/-- Inverting identity coordinates gives identity coordinates. -/
@[simp]
theorem refl_symm (d : PositiveDegrees Γ) (H : DirectedWallSpaces ρ ℒ) :
    (refl d H).symm = refl d H := by
  apply ext <;> rfl

/-- Inversion reverses composition. -/
@[simp]
theorem symm_trans (E : CoordinateChange d e H H') (F : CoordinateChange e p H' H'') :
    (E.trans F).symm = F.symm.trans E.symm := by
  apply ext <;> rfl

/-- Composing a coordinate change with its inverse gives identity coordinates. -/
@[simp]
theorem self_trans_symm (E : CoordinateChange d e H H') : E.trans E.symm = refl d H := by
  apply ext <;> ext x <;> simp

/-- The inverse coordinate change is also a left inverse. -/
@[simp]
theorem symm_trans_self (E : CoordinateChange d e H H') : E.symm.trans E = refl e H' := by
  apply ext <;> ext x <;> simp

/-- A coordinate change carries the homogeneous piece of degree `n` onto the piece of the
transported degree. -/
theorem map_piece_eq (E : CoordinateChange d e H H') (n : Γ) :
    (ℒ n).map E.lieEquiv.toLieHom.toLinearMap = ℳ (E.degreeEquiv n) := by
  ext y
  obtain ⟨x, rfl⟩ := E.lieEquiv.surjective y
  simpa [Submodule.mem_map] using (E.piece_mem_iff n x).symm

/-- A coordinate change carries the wall submodule of degree `n` and normal `m` onto the
wall submodule of the transported degree and normal `m ∘ T_Λ⁻¹`. -/
theorem map_wall_eq (E : CoordinateChange d e H H') (n : Γ) (m : Λ →+ ℤ) :
    (H.wall n m).map E.lieEquiv.toLieHom.toLinearMap =
      H'.wall (E.degreeEquiv n) (m.comp (E.tangentEquiv.symm : Λ' →+ Λ)) := by
  ext y
  obtain ⟨x, rfl⟩ := E.lieEquiv.surjective y
  simpa [Submodule.mem_map] using (E.wall_mem_iff n m x).symm

/-- The positive degree map of a coordinate change, with the finite-maximum cutoff
modulus: its underlying function is the degree equivalence. -/
noncomputable def degreeMap (E : CoordinateChange d e H H') : PositiveDegreeMap d e :=
  .ofInjectiveOn E.degreeEquiv (fun n hn => (E.monoid_mem_iff n).mpr hn)
    E.degreeEquiv.injective.injOn

@[simp]
theorem degreeMap_apply (E : CoordinateChange d e H H') (n : Γ) :
    E.degreeMap n = E.degreeEquiv n :=
  PositiveDegreeMap.ofInjectiveOn_apply _ _ _ n

/-- The modulus of the degree map is the least source cutoff covering each target cutoff. -/
theorem degreeMap_modulus_le_iff (E : CoordinateChange d e H H') (k l : ℕ) :
    E.degreeMap.modulus k ≤ l ↔
      ∀ n ∈ d.monoid, e.degree (E.degreeEquiv n) ≤ k → d.degree n ≤ l :=
  PositiveDegreeMap.ofInjectiveOn_modulus_le_iff _ _ _ k l

/-- If the source degree is bounded by `c` times the target degree under the degree
equivalence, the modulus at `k` is at most `c * k`. -/
theorem degreeMap_modulus_le_of_degree_le (E : CoordinateChange d e H H') (c k : ℕ)
    (h : ∀ n ∈ d.monoid, d.degree n ≤ c * e.degree (E.degreeEquiv n)) :
    E.degreeMap.modulus k ≤ c * k := by
  rw [E.degreeMap_modulus_le_iff]
  intro n hn hk
  push_cast
  exact (h n hn).trans (mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg c))

/-- If the degree functions agree under the degree equivalence, a coordinate change gives
maps at the same order: the modulus at `k` is at most `k`. -/
theorem degreeMap_modulus_le_of_degree_comp (E : CoordinateChange d e H H')
    (h : e.degree.comp (E.degreeEquiv : Γ →+ Γ') = d.degree) (k : ℕ) :
    E.degreeMap.modulus k ≤ k := by
  simpa using E.degreeMap_modulus_le_of_degree_le 1 k fun n _ => by simp [← h]

end CoordinateChange

namespace CoordinateChange

/-- Relabelling tangent directions along `T` is a coordinate change with identity degree
and Lie coordinates, for any positive degree data. -/
def ofTangentEquiv (d : PositiveDegrees Γ) (H : DirectedWallSpaces ρ ℒ) (T : Λ ≃+ Λ') :
    CoordinateChange d d H (H.mapTangent (T : Λ →+ Λ')) where
  degreeEquiv := AddEquiv.refl Γ
  tangentEquiv := T
  lieEquiv := LieEquiv.refl
  monoid_mem_iff _ := Iff.rfl
  map_direction _ := rfl
  piece_mem_iff _ _ := Iff.rfl
  wall_mem_iff n m x := by
    rw [LieEquiv.refl_apply, AddEquiv.refl_apply, H.mapTangent_wall_comp_symm T n m]

@[simp]
theorem ofTangentEquiv_degreeEquiv (d : PositiveDegrees Γ) (H : DirectedWallSpaces ρ ℒ)
    (T : Λ ≃+ Λ') : (ofTangentEquiv d H T).degreeEquiv = AddEquiv.refl Γ := (rfl)

@[simp]
theorem ofTangentEquiv_tangentEquiv (d : PositiveDegrees Γ) (H : DirectedWallSpaces ρ ℒ)
    (T : Λ ≃+ Λ') : (ofTangentEquiv d H T).tangentEquiv = T := (rfl)

@[simp]
theorem ofTangentEquiv_lieEquiv (d : PositiveDegrees Γ) (H : DirectedWallSpaces ρ ℒ)
    (T : Λ ≃+ Λ') : (ofTangentEquiv d H T).lieEquiv = LieEquiv.refl := (rfl)

variable {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {p : PositiveDegrees Γ''}
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ' ℳ} {H'' : DirectedWallSpaces ρ'' ℋ}

/-- The graded Lie homomorphism associated to a coordinate change, with its cutoff modulus. -/
noncomputable def gradedLieHom (E : CoordinateChange d e H H') : GradedLieHom E.degreeMap ℒ ℳ where
  toLieHom := E.lieEquiv.toLieHom
  map_mem hx := by
    simpa only [degreeMap_apply, LieEquiv.coe_toLieHom] using (E.piece_mem_iff _ _).mpr hx
@[simp] theorem gradedLieHom_apply (E : CoordinateChange d e H H') (x : L) :
    E.gradedLieHom x = E.lieEquiv x := (rfl)

/-- Restrict the coefficient scalars of a coordinate change along a compatibly acting ring `S`. -/
def restrictScalars (E : CoordinateChange d e H H') (S : Type*) [CommRing S] [SMul S R]
    [LieAlgebra S L] [IsScalarTower S R L] [LieAlgebra S L'] [IsScalarTower S R L'] :
    CoordinateChange d e (H.restrictScalars S) (H'.restrictScalars S) where
  degreeEquiv := E.degreeEquiv
  tangentEquiv := E.tangentEquiv
  lieEquiv :=
    { toLieHom := E.lieEquiv.toLieHom.restrictScalars S
      invFun := E.lieEquiv.symm
      left_inv := fun x => (congrArg E.lieEquiv.symm
        (LieHom.restrictScalars_apply (R := S) E.lieEquiv.toLieHom x)).trans (E.lieEquiv.left_inv x)
      right_inv := fun x => (LieHom.restrictScalars_apply (R := S) E.lieEquiv.toLieHom
        (E.lieEquiv.symm x)).trans (E.lieEquiv.right_inv x) }
  monoid_mem_iff := E.monoid_mem_iff
  map_direction := E.map_direction
  piece_mem_iff n x := by
    -- The Lie equivalence is built from the restricted hom above. Its coercion must
    -- be exposed before LieHom.restrictScalars_apply matches in both membership proofs.
    change E.lieEquiv.toLieHom.restrictScalars S x ∈ _ ↔ _
    rw [LieHom.restrictScalars_apply]; exact E.piece_mem_iff n x
  wall_mem_iff n m x := by
    simp only [restrictScalars_wall, Submodule.restrictScalars_mem]
    change E.lieEquiv.toLieHom.restrictScalars S x ∈ _ ↔ _
    rw [LieHom.restrictScalars_apply]; exact E.wall_mem_iff n m x

section RestrictScalars
variable {S : Type*} [CommRing S] [SMul S R] [LieAlgebra S L] [IsScalarTower S R L]
  [LieAlgebra S L'] [IsScalarTower S R L'] [LieAlgebra S L''] [IsScalarTower S R L'']
@[simp] theorem restrictScalars_degreeEquiv (E : CoordinateChange d e H H') :
    (E.restrictScalars S).degreeEquiv = E.degreeEquiv := (rfl)
@[simp] theorem restrictScalars_degreeMap (E : CoordinateChange d e H H') :
    (E.restrictScalars S).degreeMap = E.degreeMap := (rfl)
@[simp] theorem restrictScalars_tangentEquiv (E : CoordinateChange d e H H') :
    (E.restrictScalars S).tangentEquiv = E.tangentEquiv := (rfl)
@[simp] theorem restrictScalars_lieEquiv_apply (E : CoordinateChange d e H H') (x : L) :
    (E.restrictScalars S).lieEquiv x = E.lieEquiv x :=
  LieHom.restrictScalars_apply (R := S) E.lieEquiv.toLieHom x
@[simp] theorem restrictScalars_refl :
    (refl d H).restrictScalars S = refl d (H.restrictScalars S) := by
  apply ext <;> ext x <;> simp
@[simp] theorem restrictScalars_symm (E : CoordinateChange d e H H') :
    E.symm.restrictScalars S = (E.restrictScalars S).symm := by
  apply ext <;> ext x <;> simp; rfl
@[simp] theorem restrictScalars_trans (E : CoordinateChange d e H H')
    (F : CoordinateChange e p H' H'') :
    (E.trans F).restrictScalars S = (E.restrictScalars S).trans (F.restrictScalars S) := by
  apply ext <;> ext x <;> simp
end RestrictScalars

section Completed
variable [DecidableEq Γ] [DecidableEq Γ'] [DecidableEq Γ''] [SMul ℚ R]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieAlgebra ℚ L''] [IsScalarTower ℚ R L''] [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ]
  [GradedLieAlgebra ℋ] [IsPositiveGrading d ℒ] [IsPositiveGrading e ℳ] [IsPositiveGrading p ℋ]

theorem restrictScalars_completedMap (E : CoordinateChange d e H H') :
    (E.restrictScalars ℚ).gradedLieHom.completedMap =
      (E.gradedLieHom.restrictScalars ℚ).completedMap :=
  GradedLieHom.completedMap_congr _ _ fun _ => by simp

private theorem completedMap_symm_comp (E : CoordinateChange d e H H') :
    E.symm.gradedLieHom.completedMap.comp E.gradedLieHom.completedMap =
      MonoidHom.id (d.completedBCHGroup ℒ) := by
  rw [← GradedLieHom.completedMap_comp]
  exact (GradedLieHom.completedMap_congr _ (GradedLieHom.id ℒ) fun _ => by simp).trans
    GradedLieHom.completedMap_id

/-- The isomorphism of completed BCH groups induced by a coordinate change. -/
noncomputable def completedEquiv (E : CoordinateChange d e H H') :
    d.completedBCHGroup ℒ ≃* e.completedBCHGroup ℳ :=
  E.gradedLieHom.completedMap.toMulEquiv E.symm.gradedLieHom.completedMap E.completedMap_symm_comp
    (by have h := E.symm.completedMap_symm_comp; rwa [symm_symm] at h)

@[simp] theorem completedEquiv_apply (E : CoordinateChange d e H H') (g : d.completedBCHGroup ℒ) :
    E.completedEquiv g = E.gradedLieHom.completedMap g := (rfl)
@[simp] theorem completedEquiv_symm_apply (E : CoordinateChange d e H H')
    (g : e.completedBCHGroup ℳ) : E.completedEquiv.symm g = E.symm.gradedLieHom.completedMap g :=
  (rfl)
private theorem completedEquiv_eq_refl {ρ' : Γ →+ Λ'} {H' : DirectedWallSpaces ρ' ℒ}
    (E : CoordinateChange d d H H') (hL : ∀ x, E.lieEquiv x = x) :
    E.completedEquiv = MulEquiv.refl (d.completedBCHGroup ℒ) := by
  ext g : 1; exact DFunLike.congr_fun ((GradedLieHom.completedMap_congr _ (GradedLieHom.id ℒ)
    fun _ => by simp [hL]).trans GradedLieHom.completedMap_id) g
@[simp] theorem completedEquiv_refl :
    (refl d H).completedEquiv = MulEquiv.refl (d.completedBCHGroup ℒ) :=
  completedEquiv_eq_refl _ fun _ => rfl
@[simp] theorem completedEquiv_symm (E : CoordinateChange d e H H') :
    E.symm.completedEquiv = E.completedEquiv.symm := by ext g : 1; rfl
@[simp] theorem completedEquiv_trans (E : CoordinateChange d e H H')
    (F : CoordinateChange e p H' H'') :
    (E.trans F).completedEquiv = E.completedEquiv.trans F.completedEquiv := by
  ext g : 1; exact DFunLike.congr_fun ((GradedLieHom.completedMap_congr (E.trans F).gradedLieHom
    (F.gradedLieHom.comp E.gradedLieHom) fun _ => by simp).trans
      (GradedLieHom.completedMap_comp _ _)) g
@[simp] theorem completedEquiv_ofTangentEquiv (T : Λ ≃+ Λ') :
    (ofTangentEquiv d H T).completedEquiv = MulEquiv.refl (d.completedBCHGroup ℒ) :=
  completedEquiv_eq_refl _ fun _ => rfl
@[simp] theorem completedEquiv_restrictScalars_ofTangentEquiv (T : Λ ≃+ Λ') :
    ((ofTangentEquiv d H T).restrictScalars ℚ).completedEquiv =
      MulEquiv.refl (d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ)) :=
  completedEquiv_eq_refl _ fun x => by simp
open CompletedGroup in
/-- Projection of a transported element can be computed at any sufficient source cutoff. -/
theorem projection_restrictScalars_completedEquiv (E : CoordinateChange d e H H') (k : ℕ)
    {a : ℕ} (ha : E.degreeMap.modulus k ≤ a)
    (g : d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ)) :
    projection k ((E.restrictScalars ℚ).completedEquiv g) =
      BCHGroup.map ((E.gradedLieHom.restrictScalars ℚ).truncatedMap k ha) (projection a g) := by
  rw [completedEquiv_apply, E.restrictScalars_completedMap,
    GradedLieHom.projection_completedMap_of_le _ ha, LieHom.restrictScalars_self]

end Completed
end CoordinateChange

section Ray
variable {Γ Γ' Γ'' Λ Λ' Λ'' R L L' L'' : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
  [AddCommGroup Γ''] [AddCommMonoid Λ] [AddCommMonoid Λ'] [AddCommMonoid Λ''] [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ρ'' : Γ'' →+ Λ''} {ℒ : Γ → Submodule R L}
  {ℳ : Γ' → Submodule R L'} {ℋ : Γ'' → Submodule R L''} {d : PositiveDegrees Γ}
  {e : PositiveDegrees Γ'} {p : PositiveDegrees Γ''} {H : DirectedWallSpaces ρ ℒ}
  {H' : DirectedWallSpaces ρ' ℳ} {H'' : DirectedWallSpaces ρ'' ℋ}
namespace CoordinateChange

private def mapRay (E : CoordinateChange d e H H') (w : SupportedRay d) : SupportedRay e where
  generator := E.degreeEquiv w.generator
  isPrimitive := E.degreeEquiv.toIntLinearEquiv.isPrimitive_iff.mpr w.isPrimitive
  supported := let ⟨a, ha, haw⟩ := w.supported;
    ⟨a, ha, by simpa only [← map_zsmul] using (E.monoid_mem_iff _).mpr haw⟩

/-- The equivalence of supported rays induced by the degree equivalence of a coordinate change. -/
def rayEquiv (E : CoordinateChange d e H H') : SupportedRay d ≃ SupportedRay e where
  toFun := E.mapRay
  invFun := E.symm.mapRay
  left_inv w := SupportedRay.ext (E.degreeEquiv.symm_apply_apply w.generator)
  right_inv w := SupportedRay.ext (E.degreeEquiv.apply_symm_apply w.generator)
@[simp] theorem rayEquiv_generator (E : CoordinateChange d e H H') (w : SupportedRay d) :
    (E.rayEquiv w).generator = E.degreeEquiv w.generator := (rfl)
@[simp] theorem mem_rayDegrees_rayEquiv (E : CoordinateChange d e H H') (w : SupportedRay d)
    (n : Γ) : E.degreeEquiv n ∈ (E.rayEquiv w).rayDegrees ↔ n ∈ w.rayDegrees := by
  simp only [SupportedRay.mem_rayDegrees, E.monoid_mem_iff, rayEquiv_generator, ← map_zsmul,
    E.degreeEquiv.injective.eq_iff]
@[simp] theorem rayEquiv_refl : (refl d H).rayEquiv = Equiv.refl (SupportedRay d) := by ext w; rfl
@[simp] theorem rayEquiv_symm (E : CoordinateChange d e H H') :
    E.symm.rayEquiv = E.rayEquiv.symm := by ext w; rfl
@[simp] theorem rayEquiv_trans (E : CoordinateChange d e H H') (F : CoordinateChange e p H' H'') :
    (E.trans F).rayEquiv = E.rayEquiv.trans F.rayEquiv := by ext w; rfl
@[simp] theorem restrictScalars_rayEquiv (S : Type*) [CommRing S] [SMul S R]
    [LieAlgebra S L] [IsScalarTower S R L] [LieAlgebra S L'] [IsScalarTower S R L']
    (E : CoordinateChange d e H H') : (E.restrictScalars S).rayEquiv = E.rayEquiv := by ext w; rfl

/-- A coordinate change carries each supported-ray wall sum into the transported one. -/
theorem map_mem_raySubmodule (E : CoordinateChange d e H H') (w : SupportedRay d) (m : Λ →+ ℤ)
    {x : L} (hx : x ∈ H.raySubmodule w m) :
    E.gradedLieHom x ∈ H'.raySubmodule (E.rayEquiv w) (m.comp E.tangentEquiv.symm) :=
  H.map_mem_raySubmodule H' E.gradedLieHom E.degreeEquiv
    (fun n hn => (E.mem_rayDegrees_rayEquiv w n).mpr hn)
    (fun n _ _ h => (E.wall_mem_iff n m _).mpr h) hx

end CoordinateChange

variable [DecidableEq Γ] [DecidableEq Γ'] [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading e ℳ]

/-- A graded homomorphism preserving a ray sum also preserves its image at any
target cutoff covered by the source cutoff. -/
theorem truncatedMap_mem_raySubmodule {T : PositiveDegreeMap d e} (f : GradedLieHom T ℒ ℳ)
    {w : SupportedRay d} {v : SupportedRay e} {m : Λ →+ ℤ} {m' : Λ' →+ ℤ}
    (hf : ∀ x ∈ H.raySubmodule w m, f x ∈ H'.raySubmodule v m')
    {a k : ℕ} (ha : T.modulus k ≤ a)
    {x : d.truncatedLie ℒ a} (hx : x ∈ (H.truncated d a).raySubmodule w m) :
    f.truncatedMap k ha x ∈ (H'.truncated e k).raySubmodule v m' := by
  rw [H.truncated_raySubmodule] at hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  rw [LieHom.coe_toLinearMap, LieIdeal.mkQ_apply, GradedLieHom.truncatedMap_mk,
    ← LieIdeal.mkQ_apply]
  exact H'.mkQ_mem_truncated_raySubmodule e k (hf y hy)

/-- The same preservation holds for the Lie subalgebras of truncated rays. -/
theorem truncatedMap_mem_wallRayLieSubalgebra {T : PositiveDegreeMap d e}
    (f : GradedLieHom T ℒ ℳ) {w : SupportedRay d} {v : SupportedRay e}
    {m : Λ →+ ℤ} {m' : Λ' →+ ℤ}
    (hf : ∀ x ∈ H.raySubmodule w m, f x ∈ H'.raySubmodule v m')
    {a k : ℕ} (ha : T.modulus k ≤ a)
    {x : d.truncatedLie ℒ a} (hx : x ∈ (H.truncated d a).wallRayLieSubalgebra w m) :
    f.truncatedMap k ha x ∈ (H'.truncated e k).wallRayLieSubalgebra v m' :=
  (mem_wallRayLieSubalgebra _ _ _ _).mpr <|
    truncatedMap_mem_raySubmodule f hf ha ((mem_wallRayLieSubalgebra _ _ _ _).mp hx)

namespace CoordinateChange

/-- At finite order, a coordinate change preserves truncated supported-ray wall sums. -/
theorem truncatedMap_mem_raySubmodule (E : CoordinateChange d e H H') (w : SupportedRay d)
    (m : Λ →+ ℤ) {a k : ℕ} (ha : E.degreeMap.modulus k ≤ a)
    {x : d.truncatedLie ℒ a} (hx : x ∈ (H.truncated d a).raySubmodule w m) :
    E.gradedLieHom.truncatedMap k ha x ∈
      (H'.truncated e k).raySubmodule (E.rayEquiv w) (m.comp E.tangentEquiv.symm) := by
  exact DirectedWallSpaces.truncatedMap_mem_raySubmodule E.gradedLieHom
    (fun _ => E.map_mem_raySubmodule w m) ha hx

/-- At finite order, a coordinate change preserves truncated wall ray Lie subalgebras. -/
theorem truncatedMap_mem_wallRayLieSubalgebra (E : CoordinateChange d e H H') (w : SupportedRay d)
    (m : Λ →+ ℤ) {a k : ℕ} (ha : E.degreeMap.modulus k ≤ a)
    {x : d.truncatedLie ℒ a} (hx : x ∈ (H.truncated d a).wallRayLieSubalgebra w m) :
    E.gradedLieHom.truncatedMap k ha x ∈
      (H'.truncated e k).wallRayLieSubalgebra (E.rayEquiv w) (m.comp E.tangentEquiv.symm) :=
  DirectedWallSpaces.truncatedMap_mem_wallRayLieSubalgebra E.gradedLieHom
    (fun _ => E.map_mem_raySubmodule w m) ha hx
end CoordinateChange
end Ray

section WallGroup
variable {Γ Γ' Γ'' Λ Λ' Λ'' L L' L'' : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
  [AddCommGroup Γ''] [DecidableEq Γ] [DecidableEq Γ'] [DecidableEq Γ''] [AddCommMonoid Λ]
  [AddCommMonoid Λ'] [AddCommMonoid Λ''] [LieRing L] [LieAlgebra ℚ L] [LieRing L'] [LieAlgebra ℚ L']
  [LieRing L''] [LieAlgebra ℚ L''] {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ρ'' : Γ'' →+ Λ''}
  {ℒ : Γ → Submodule ℚ L} {ℳ : Γ' → Submodule ℚ L'} {ℋ : Γ'' → Submodule ℚ L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ] {d : PositiveDegrees Γ}
  {e : PositiveDegrees Γ'} {p : PositiveDegrees Γ''} [IsPositiveGrading d ℒ] [IsPositiveGrading e ℳ]
  [IsPositiveGrading p ℋ] {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ' ℳ}
  {H'' : DirectedWallSpaces ρ'' ℋ}
namespace CoordinateChange

/-- Coordinate changes preserve and reflect membership in completed wall groups. -/
theorem completedMap_mem_wallGroup_iff (E : CoordinateChange d e H H') (w : SupportedRay d)
    (m : Λ →+ ℤ) (g : d.completedBCHGroup ℒ) :
    E.gradedLieHom.completedMap g ∈ H'.wallGroup e (E.rayEquiv w) (m.comp E.tangentEquiv.symm) ↔
      g ∈ H.wallGroup d w m := by
  refine ⟨fun hg => ?_,
    fun hg => completedMap_mem_wallGroup E.gradedLieHom (fun _ => E.map_mem_raySubmodule w m) hg⟩
  have h := completedMap_mem_wallGroup E.symm.gradedLieHom
    (fun _ => E.symm.map_mem_raySubmodule (E.rayEquiv w) (m.comp E.tangentEquiv.symm)) hg
  have hinv := DFunLike.congr_fun E.completedMap_symm_comp g
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at hinv
  rw [hinv] at h; simpa [AddMonoidHom.comp_assoc] using h

@[simp] theorem map_wallGroup (E : CoordinateChange d e H H') (w : SupportedRay d) (m : Λ →+ ℤ) :
    (H.wallGroup d w m).map E.completedEquiv =
      H'.wallGroup e (E.rayEquiv w) (m.comp E.tangentEquiv.symm) := by
  ext g; rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv]
  simpa only [← completedEquiv_apply, MulEquiv.apply_symm_apply] using
    (E.completedMap_mem_wallGroup_iff w m (E.completedEquiv.symm g)).symm

/-- The isomorphism of completed wall groups induced by a coordinate change. -/
noncomputable def wallGroupEquiv (E : CoordinateChange d e H H') (w : SupportedRay d) (m : Λ →+ ℤ) :
    H.wallGroup d w m ≃* H'.wallGroup e (E.rayEquiv w) (m.comp E.tangentEquiv.symm) :=
  (E.completedEquiv.subgroupMap (H.wallGroup d w m)).trans
    (MulEquiv.subgroupCongr (E.map_wallGroup w m))
@[simp] theorem coe_wallGroupEquiv_apply (E : CoordinateChange d e H H') (w : SupportedRay d)
    (m : Λ →+ ℤ) (g : H.wallGroup d w m) :
    (E.wallGroupEquiv w m g : e.completedBCHGroup ℳ) = E.completedEquiv g := (rfl)
@[simp] theorem coe_wallGroupEquiv_symm_apply (E : CoordinateChange d e H H') (w : SupportedRay d)
    (m : Λ →+ ℤ) (g : H'.wallGroup e (E.rayEquiv w) (m.comp E.tangentEquiv.symm)) :
    ((E.wallGroupEquiv w m).symm g : d.completedBCHGroup ℒ) = E.completedEquiv.symm g := by
  apply E.completedEquiv.injective
  rw [← coe_wallGroupEquiv_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
end CoordinateChange
end WallGroup

end TauCeti.DirectedWallSpaces
