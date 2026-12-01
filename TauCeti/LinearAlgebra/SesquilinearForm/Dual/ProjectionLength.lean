/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import TauCeti.RingTheory.Length

/-!
# The dual index of a projected lattice

Let `O` be a Noetherian domain of dimension at most one with fraction field `K` (for instance a
discrete valuation ring), `V` a finite-dimensional `K`-space and `B` a form on `V`,
`σ`-semilinear in its first variable and `K`-linear in its second, with `σ(O) ⊆ O`. Write
`v(a) = WithZero.log (Ring.ordFrac O a)`, the normalized valuation when `O` is a discrete valuation
ring, and `L^∨ = {x | B x L ⊆ O}` for the dual (`LinearMap.dualSubmodule`).

For a subspace `Z` with a complement `Q` orthogonal to `Z` (for instance `Q = Z^⊥` when
`V = Z ⊕ Z^⊥`), the projection `P` onto `Z` along `Q` and a full lattice `M`, the dual of `P M`
inside `Z` is `M^∨ ∩ Z` (`LinearMap.dualSubmodule_map_projectionOnto`). If `a ∈ O` is nonzero and
`a (M ∩ Z) ⊆ M^∨`, then `a (M ∩ Z) ⊆ P M ∩ (P M)^∨`, so

`length (P M / (P M ∩ (P M)^∨)) ≤ length (P M / (M ∩ Z)) + v(a) · dim Z`

(`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le`), because `M ∩ Z` is a full
lattice of `Z` whose quotient by `a (M ∩ Z)` has length `v(a) · dim Z`. The same bound holds for
the index `idx(P M, (P M)^∨)`, which is at most the left side
(`LinearMap.lengthIndex_map_projectionOnto_dualSubmodule_le`), and with `a = d b` for
`d M' ⊆ M^∨` and `b (M ∩ Z) ⊆ M'`
(`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le_of_le`).

The underlying lattice statement (`Submodule.length_quotient_le_of_smul_mem`) is: for full
lattices `X ≤ A` and a submodule `Y` with `a X ⊆ Y`,
`length (A / (A ∩ Y)) ≤ length (A / X) + v(a) · dim V`.

## Main statements

* `Submodule.length_quotient_le_of_smul_mem`: the colength of `A ∩ Y` in `A` is at most
  `length (A / X) + v(a) · dim V` when `X ≤ A` and `a X ⊆ Y`.
* `LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le`: the dual index bound for a
  projected lattice.
* `LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le_of_le`: the same bound through an
  auxiliary lattice `M'` with `d M' ⊆ M^∨` and `b (M ∩ Z) ⊆ M'`.
* `LinearMap.lengthIndex_map_projectionOnto_dualSubmodule_le`: the bound for the signed index.
-/

public section

open Module TauCeti
open scoped Pointwise

namespace Submodule

variable {O : Type*} (K : Type*) {V : Type*} [CommRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [IsNoetherianRing O] [Ring.KrullDimLE 1 O] [Nontrivial O]

/-- **Colength through a scaled sublattice.** Let `X ≤ A` be full lattices, `Y` a submodule and
`a ∈ O` nonzero with `a X ⊆ Y`. Then the colength of `A ∩ Y` in `A` is at most
`length (A / X) + v(a) · dim V`, with `v = log ∘ Ring.ordFrac O`. -/
theorem length_quotient_le_of_smul_mem {A X Y : Submodule O V} [A.IsFullLattice K]
    [X.IsFullLattice K] (hXA : X ≤ A) {a : O} (ha : a ≠ 0) (hY : ∀ x ∈ X, a • x ∈ Y) :
    ((length O (A ⧸ Y.comap A.subtype)).toNat : ℤ) ≤
      (length O (A ⧸ X.comap A.subtype)).toNat +
        WithZero.log (Ring.ordFrac O (algebraMap O K a)) * finrank K V := by
  have : IsDomain O := (IsFractionRing.injective O K).isDomain _
  have ha' : algebraMap O K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr ha
  set u : Kˣ := Units.mk0 _ ha'
  have hu : ∀ x : V, u • x = a • x := fun x ↦ by
    rw [Units.smul_def, Units.val_mk0, algebraMap_smul]
  have huX : ∀ y ∈ u • X, y ∈ X ⊓ Y := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_smul_pointwise_iff_exists _ _ _ |>.mp hy
    rw [hu]
    exact ⟨X.smul_mem a hx, hY x hx⟩
  have huA : u • X ≤ A ⊓ Y := fun y hy ↦ ⟨hXA (huX y hy).1, (huX y hy).2⟩
  -- `length (A / uX) = length ((A ∩ Y) / uX) + length (A / (A ∩ Y))`.
  have hsplit := length_quotient_comap_subtype_eq_add huA (inf_le_left : A ⊓ Y ≤ A)
  rw [comap_inf, comap_subtype_self, top_inf_eq] at hsplit
  have hfin := length_quotient_comap_subtype_ne_top K (IsLattice.fg K A) (u • X)
  have hle : (length O (A ⧸ Y.comap A.subtype)).toNat ≤
      (length O (A ⧸ (u • X).comap A.subtype)).toNat :=
    ENat.toNat_le_toNat (hsplit ▸ le_add_self) hfin
  have hidx := lengthIndex_add_lengthIndex K A X (u • X)
  rw [lengthIndex_of_le hXA, lengthIndex_smul_right_self K X u,
    lengthIndex_of_le (huA.trans inf_le_left)] at hidx
  rw [show ((u : Kˣ) : K) = algebraMap O K a from rfl] at hidx
  omega

end Submodule

namespace LinearMap

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [IsNoetherianRing O] [Ring.KrullDimLE 1 O] [Nontrivial O] [AddCommGroup V] [Module K V]
  [Module O V] [IsScalarTower O K V] {σ : K →+* K} (B : V →ₛₗ[σ] V →ₗ[K] K)
  (hσ : ∀ r : O, σ (algebraMap O K r) ∈ (1 : Submodule O K))
  {Z Q : Submodule K V} (h : IsCompl Z Q) (M : Submodule O V) [M.IsFullLattice K]

omit [IsFractionRing O K] [IsNoetherianRing O] [Ring.KrullDimLE 1 O] [Nontrivial O]
  [M.IsFullLattice K] in
/-- `M ∩ Z` lies in the projection `P M` of `M` to `Z`. -/
private theorem comap_subtype_le_map_projectionOnto :
    M.comap (Z.subtype.restrictScalars O) ≤ M.map ((Z.projectionOnto Q h).restrictScalars O) :=
  fun z hz ↦ ⟨z, hz, by simp⟩

/-- **The dual index of a projected lattice.** Let `Z` have a complement `Q` orthogonal to `Z`,
`P` the projection onto `Z` along `Q`, `M` a full lattice and `a ∈ O` nonzero with
`a (M ∩ Z) ⊆ M^∨`. Then, with duals in `Z` taken for the restricted form,
`length (P M / (P M ∩ (P M)^∨)) ≤ length (P M / (M ∩ Z)) + v(a) · dim Z`. -/
theorem length_quotient_dualSubmodule_map_projectionOnto_le (hQ : Q ≤ Z.orthogonalBilin B) {a : O}
    (ha : a ≠ 0)
    (hM : ∀ z : Z, (z : V) ∈ M → a • (z : V) ∈ B.dualSubmodule hσ M) :
    ((length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        ((B.domRestrict₁₂ Z Z).dualSubmodule hσ
          (M.map ((Z.projectionOnto Q h).restrictScalars O))).comap
            (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat : ℤ) ≤
      (length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        (M.comap (Z.subtype.restrictScalars O)).comap
          (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat +
        WithZero.log (Ring.ordFrac O (algebraMap O K a)) * finrank K Z := by
  have := Submodule.isFullLattice_map (A := K) M (Z.projectionOnto Q h)
    (Submodule.projectionOnto_surjective h)
  have := Submodule.isFullLattice_comap (A := K) M Z.subtype Z.injective_subtype
  refine Submodule.length_quotient_le_of_smul_mem K
    (comap_subtype_le_map_projectionOnto h M) ha fun z hz ↦ ?_
  rw [dualSubmodule_map_projectionOnto B hσ h hQ, Submodule.mem_comap]
  simpa using hM z hz

/-- **The dual index of a projected lattice, through an auxiliary lattice.** If `d M' ⊆ M^∨` and
`b (M ∩ Z) ⊆ M'` for nonzero `b, d ∈ O`, then
`length (P M / (P M ∩ (P M)^∨)) ≤ length (P M / (M ∩ Z)) + (v(b) + v(d)) · dim Z`. For a discrete
valuation ring and `b = ϖ ^ J` this is the bound with `dim Z · (J + v(d))`. -/
theorem length_quotient_dualSubmodule_map_projectionOnto_le_of_le
    (hQ : Q ≤ Z.orthogonalBilin B) {M' : Submodule O V}
    {b d : O} (hb : b ≠ 0) (hd : d ≠ 0) (hdM : ∀ x ∈ M', d • x ∈ B.dualSubmodule hσ M)
    (hbM : ∀ z : Z, (z : V) ∈ M → b • (z : V) ∈ M') :
    ((length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        ((B.domRestrict₁₂ Z Z).dualSubmodule hσ
          (M.map ((Z.projectionOnto Q h).restrictScalars O))).comap
            (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat : ℤ) ≤
      (length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        (M.comap (Z.subtype.restrictScalars O)).comap
          (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat +
        (WithZero.log (Ring.ordFrac O (algebraMap O K b)) +
          WithZero.log (Ring.ordFrac O (algebraMap O K d))) * finrank K Z := by
  have : IsDomain O := (IsFractionRing.injective O K).isDomain _
  have hinj := IsFractionRing.injective O K
  have h := length_quotient_dualSubmodule_map_projectionOnto_le B hσ h M hQ (a := d * b)
    (mul_ne_zero hd hb) fun z hz ↦ by simpa [mul_smul] using hdM _ (hbM z hz)
  rw [map_mul, map_mul, WithZero.log_mul (by simpa using hinj.ne hd)
    (by simpa using hinj.ne hb)] at h
  linarith

/-- **The signed dual index of a projected lattice.** Under the hypotheses of
`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le`, the index of `(P M)^∨` in `P M`
satisfies `idx(P M, (P M)^∨) ≤ length (P M / (M ∩ Z)) + v(a) · dim Z`. -/
theorem lengthIndex_map_projectionOnto_dualSubmodule_le (hQ : Q ≤ Z.orthogonalBilin B) {a : O}
    (ha : a ≠ 0)
    (hM : ∀ z : Z, (z : V) ∈ M → a • (z : V) ∈ B.dualSubmodule hσ M) :
    Submodule.lengthIndex (M.map ((Z.projectionOnto Q h).restrictScalars O))
        ((B.domRestrict₁₂ Z Z).dualSubmodule hσ
          (M.map ((Z.projectionOnto Q h).restrictScalars O))) ≤
      (length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        (M.comap (Z.subtype.restrictScalars O)).comap
          (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat +
        WithZero.log (Ring.ordFrac O (algebraMap O K a)) * finrank K Z :=
  (Submodule.lengthIndex_le _ _).trans
    (length_quotient_dualSubmodule_map_projectionOnto_le B hσ h M hQ ha hM)

end LinearMap
