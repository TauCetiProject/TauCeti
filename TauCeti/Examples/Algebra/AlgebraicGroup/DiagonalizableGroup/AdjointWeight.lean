/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Classification
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Root.Adjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.MonoidAlgebra.NotReduced

/-!
# The intersection of the kernels of the roots of a torus, `GL₂` and `SL₂`

Let `T = D(X)` be a diagonalizable subgroup of a connected affine group `G`, let `Q` be the subgroup
of `X` that the nontrivial adjoint weights of `T` generate, and let `Z = D(X ⧸ Q)`, a central
subgroup of `G`. An `A`-valued point of `T` is a homomorphism `f : X →* Aˣ`, and it lies in `Z` when
`f` is trivial on `Q`.

* For `G = T` a split torus, `Q` is trivial and `Z = T`. Every character of `T` is a character of
  `G`.
* For `G = GL₂` with the diagonal torus, `Q` consists of the characters with coordinate sum zero and
  `Z` is the group of the scalar matrices. The square of the first coordinate character agrees
  modulo `Q` with the determinant.
* For `G = SL₂` with the diagonal torus, `Q` consists of the even characters and `Z = μ₂`, which is
  not reduced in characteristic `2`.
-/

public section

open TauCeti

namespace TauCeti.Examples.AdjointWeight

universe u

variable (k : Type u) [Field k]

section Torus

variable (n : ℕ)

/-- A split torus has no nontrivial adjoint weight for itself. -/
theorem nontrivialAdjointWeights_id_torus :
    Derivation.nontrivialAdjointWeights
      (BialgHom.id k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))) = ∅ := by
  rw [← BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty]
  refine le_antisymm ((BialgHom.centralizerHopfIdeal_le_kerOfSurjective _
    Function.surjective_id).trans fun x hx ↦ ?_) bot_le
  exact HopfIdeal.mem_bot.mpr ((HopfIdeal.mem_kerOfSurjective _ _).mp hx)

/-- For `G = T` the subgroup `Q` is trivial, so `D(X ⧸ Q) = T`. -/
example : Subgroup.closure (Derivation.nontrivialAdjointWeights
    (BialgHom.id k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))))) = ⊥ := by
  rw [nontrivialAdjointWeights_id_torus, Subgroup.closure_empty]

/-- For `G = T` every character extends, with exponent `1`. -/
example (x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :
    ∃ g : GroupLike k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))),
      BialgHom.id k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) g =
        MonoidAlgebra.single (x ^ 1) 1 :=
  ⟨⟨MonoidAlgebra.single x 1, MonoidAlgebra.isGroupLikeElem_single_one x⟩, by simp⟩

end Torus

section GeneralLinear

/-- The characters of the diagonal torus of `GL₂` are the pairs of integers. -/
abbrev GLChar : Type u := Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)

/-- The coordinate character `diag (t₀, t₁) ↦ tᵢ`. -/
noncomputable abbrev glCoord (i : Fin 2) : GLChar.{u} :=
  Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)

/-- The root lattice of `GL₂`: the characters with coordinate sum zero. -/
theorem mem_closure_nontrivialAdjointWeights_GL2_iff {x : GLChar.{u}} :
    x ∈ Subgroup.closure (Derivation.nontrivialAdjointWeights
        (GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 2)).hom) ↔
      x.toAdd ⟨0⟩ + x.toAdd ⟨1⟩ = 0 := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, j, hij, rfl⟩ :=
        (GeneralLinear.mem_nontrivialAdjointWeights_diagonalTorus_iff y).mp hy
      simp only [GeneralLinear.toAdd_matrixUnitWeight_apply]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    | one => simp
    | mul y z _ _ hy hz => simp only [toAdd_mul, add_apply]; omega
    | inv y _ hy => simp only [toAdd_inv, neg_apply]; omega
  · intro hx
    have h : x = GeneralLinear.matrixUnitWeight 0 1 ^ x.toAdd ⟨0⟩ := by
      apply Multiplicative.toAdd.injective
      ext ⟨i⟩
      fin_cases i
      · simp [GeneralLinear.toAdd_matrixUnitWeight_apply]
      · simp [GeneralLinear.toAdd_matrixUnitWeight_apply]; omega
    rw [h]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure
      ((GeneralLinear.mem_nontrivialAdjointWeights_diagonalTorus_iff _).mpr
        ⟨0, 1, by decide, rfl⟩)) _

/-- For `GL₂` the subgroup `D(X ⧸ Q)` is the group of the scalar matrices: a point
`diag (f e₀, f e₁)` of the diagonal torus kills `Q` exactly when its two entries agree. -/
example {A : Type*} [CommRing A] (f : GLChar.{u} →* Aˣ) :
    Subgroup.closure (Derivation.nontrivialAdjointWeights
        (GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 2)).hom) ≤ f.ker ↔
      f (glCoord 0) = f (glCoord 1) := by
  constructor
  · intro h
    have h01 : (glCoord 1)⁻¹ * glCoord 0 ∈ f.ker :=
      h ((mem_closure_nontrivialAdjointWeights_GL2_iff k).mpr (by simp [glCoord]))
    exact (f.eq_iff.mpr h01)
  · intro h x hx
    rw [mem_closure_nontrivialAdjointWeights_GL2_iff] at hx
    have hx' : x = (glCoord 0 / glCoord 1) ^ x.toAdd ⟨0⟩ := by
      apply Multiplicative.toAdd.injective
      ext ⟨i⟩
      fin_cases i
      · simp [glCoord]
      · simp [glCoord]; omega
    rw [MonoidHom.mem_ker, hx', map_zpow, map_div, h, div_self', one_zpow]

/-- The determinant of `GL₂` restricts to the sum of the two coordinate characters. -/
theorem diagonalTorusCoordinateMap_determinantGroupLike_GL2 :
    (GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 2)).hom
        (GeneralLinear.determinantGroupLike k 2 : GeneralLinear.coordinateHopfAlgebra k 2) =
      MonoidAlgebra.single (glCoord 0 * glCoord 1) 1 := by
  have h (i j : Fin 2) : (GeneralLinear.genericMatrix k 2).map
      (GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 2)).hom i j =
        if i = j then MonoidAlgebra.single (glCoord i) 1 else 0 := by
    rw [Matrix.map_apply, GeneralLinear.genericMatrix_apply]
    exact GeneralLinear.diagonalTorusCoordinateMap_X i j
  rw [← BialgHom.val_mapGroupLike, GeneralLinear.val_mapGroupLike_determinantGroupLike,
    Matrix.det_fin_two, h, h, h, h]
  simp [MonoidAlgebra.single_mul_single]

/-- The square of the first coordinate character of `GL₂` agrees with the determinant modulo `Q`:
the exponent is `2` and the character of `GL₂` is the determinant. -/
example : (glCoord 0 ^ 2)⁻¹ * (glCoord 0 * glCoord 1) ∈
    Subgroup.closure (Derivation.nontrivialAdjointWeights
      (GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 2)).hom) :=
  (mem_closure_nontrivialAdjointWeights_GL2_iff k).mpr (by simp [glCoord])

end GeneralLinear

section SpecialLinear

/-- The root lattice of `SL₂`: the even characters. -/
theorem mem_closure_nontrivialAdjointWeights_SL2_iff
    {x : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)} :
    x ∈ Subgroup.closure (Derivation.nontrivialAdjointWeights
        (SpecialLinear.diagonalTorusCoordinateMap 1 k).hom) ↔ Even (x.toAdd ⟨0⟩) := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ :=
        (SpecialLinear.mem_nontrivialAdjointWeights_iff_exists_diagonalRoot y).mp hy
      rw [toAdd_ofAdd, SpecialLinear.diagonalRootDatum_root_apply]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    | one => simp
    | mul y z _ _ hy hz => simpa using hy.add hz
    | inv y _ hy => simpa using hy
  · rintro ⟨m, hm⟩
    let p : SplitTorus.CoordinateRootIndex (Fin 2) := ⟨(0, 1), by decide⟩
    have h : x = Multiplicative.ofAdd ((SpecialLinear.diagonalRootDatum.{u} 1).root p) ^ m := by
      apply Multiplicative.toAdd.injective
      refine Finsupp.ext fun ⟨i⟩ ↦ ?_
      fin_cases i
      simp [p, SpecialLinear.diagonalRootDatum_root_apply]; omega
    rw [h]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure
      ((SpecialLinear.mem_nontrivialAdjointWeights_iff_exists_diagonalRoot _).mpr ⟨p, rfl⟩)) _

/-- The fundamental character `diag (t, t⁻¹) ↦ t` of the diagonal torus of `SL₂`. -/
noncomputable abbrev slCoord : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ) :=
  Multiplicative.ofAdd (Finsupp.single ⟨0⟩ 1)

/-- For `SL₂` the subgroup `D(X ⧸ Q)` is `μ₂`: a point `diag (t, t⁻¹)` of the diagonal torus, with
`t = f ω` for the fundamental character `ω`, kills `Q` exactly when `t ^ 2 = 1`. -/
example {A : Type*} [CommRing A] (f : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ) →* Aˣ) :
    Subgroup.closure (Derivation.nontrivialAdjointWeights
        (SpecialLinear.diagonalTorusCoordinateMap 1 k).hom) ≤ f.ker ↔ f slCoord ^ 2 = 1 := by
  constructor
  · intro h
    have h2 : slCoord ^ 2 ∈ f.ker :=
      h ((mem_closure_nontrivialAdjointWeights_SL2_iff k).mpr (by simp [slCoord]))
    rwa [MonoidHom.mem_ker, map_pow] at h2
  · intro h (x : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) hx
    obtain ⟨m, hm⟩ := (mem_closure_nontrivialAdjointWeights_SL2_iff k).mp hx
    have hx' : x = (slCoord ^ 2) ^ m := by
      apply Multiplicative.toAdd.injective
      refine Finsupp.ext fun ⟨i⟩ ↦ ?_
      fin_cases i
      simp [slCoord]; omega
    rw [MonoidHom.mem_ker, hx', map_zpow, map_pow, h, one_zpow]

/-- In characteristic `2` the central subgroup `D(X ⧸ Q)` of `SL₂` is not reduced. -/
example [CharP k 2] : ¬ IsReduced (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ) ⧸
    Subgroup.closure (Derivation.nontrivialAdjointWeights
      (SpecialLinear.diagonalTorusCoordinateMap 1 k).hom))) := by
  refine not_isReduced_monoidAlgebra 2 (g := QuotientGroup.mk slCoord) (n := 1) ?_ ?_
  · rw [Ne, QuotientGroup.eq_one_iff, mem_closure_nontrivialAdjointWeights_SL2_iff]
    simp [slCoord]
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      mem_closure_nontrivialAdjointWeights_SL2_iff]
    simp [slCoord]

/-- The central subgroup of `SL₂` is nevertheless covered by the theorem. -/
example : BialgHom.centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom k (QuotientGroup.mk'
    (Subgroup.closure (Derivation.nontrivialAdjointWeights
      (SpecialLinear.diagonalTorusCoordinateMap 1 k).hom)))).comp
        (SpecialLinear.diagonalTorusCoordinateMap 1 k).hom) = ⊥ := by
  have := (SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra
    k 2).connectedSpace
  exact BialgHom.centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot _

end SpecialLinear

end TauCeti.Examples.AdjointWeight
