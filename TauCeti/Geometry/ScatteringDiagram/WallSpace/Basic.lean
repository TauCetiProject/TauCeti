/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Lie.Basic
public import TauCeti.Algebra.Group.Hom.Int
public import TauCeti.Algebra.Lie.CharacterBracket
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Homogeneous directed wall spaces

Wall spaces are homogeneous submodules indexed by a degree and an integral normal.
Their bracket has the normal obtained by contracting each input normal with the
other input's geometric direction. Nontangent spaces and spaces with zero normal
vanish. These conditions force commutation for proportional normals, for normals that
annihilate each other's geometric direction, and vanishing of brackets whose total direction
is annihilated by both normals.

Pulling normals back along an additive homomorphism of tangent monoids relabels the
tangent directions of a wall space (`DirectedWallSpaces.mapTangent`).

For an integral bilinear form `β` and a degree `n`, the contracted normal `v ↦ β v n` is
`LinearMap.BilinForm.normalOf β n`. An integral normal is eligible at `n`
(`LinearMap.BilinForm.IsEligibleNormal`) when it is nonzero and rationally proportional to
`normalOf β n`; for an alternating form, eligibility is preserved by the contracted bracket
normal (`LinearMap.BilinForm.IsEligibleNormal.bracketCharacter`).

The degree and tangent monoids are independent. No lattice basis, coefficient
characteristic or positivity assumption is needed for these algebraic identities.

The wall-space laws follow Definition 1.2 of Leung, Ma and Young,
*Refined scattering diagrams and theta functions from asymptotic analysis of
Maurer-Cartan equations*
([2019 preprint](https://archive.mpim-bonn.mpg.de/id/eprint/1320/1/preprint_2019_5.pdf#page=9)).
Here the complex vector spaces are generalized to submodules over any commutative
ring, with independent degree and tangent monoids related by `ρ`. We extend the
spaces by zero at nontangent indices. The definition retains the zero-normal,
rescaling and contracted-bracket laws, but omits the paper's condition (3) on an
action on a graded algebra: no such action is needed for these Lie identities.

A geometric direction `ρ n` is transverse here when it lies outside `f.ker ⊓ g.ker`.
The common-kernel calculation uses the contracted normal `f (ρ n) • g - g (ρ n) • f`.
It is the wall-space calculation for transverse joint corrections in Mandel,
*Scattering diagrams, theta functions, and refined tropical curve counts*,
proof of Theorem 2.6.

## Attribution

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/Basic.lean`
in Mei at commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f`. Original copyright and author credit are retained.

Source: https://github.com/yuma-mizuno-lean/Mei/blob/7f1e4c7714fb020473694755ad8748c8f15d0e7f/Mei/Geometry/ScatteringDiagram/WallSpace/Basic.lean

The transverse common-kernel results are adapted from
`Mei/Geometry/ScatteringDiagram/WallSpace/Normal.lean` at Mei commit
`bf3986029ff4d3eb4025d4067489511b0724374e` (Apache 2.0).
-/

public section

namespace TauCeti

variable {Γ Λ R L : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]
  [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Homogeneous submodules with the normal and bracket laws of directed walls.
For a positive grading, containment in the homogeneous pieces automatically makes
all spaces outside the nonzero positive degrees vanish. -/
structure DirectedWallSpaces (ρ : Γ →+ Λ) (ℒ : Γ → Submodule R L) where
  /-- The submodule of wall elements of a given degree and normal. -/
  wall : Γ → (Λ →+ ℤ) → Submodule R L
  /-- Wall elements are homogeneous. -/
  wall_le_piece : ∀ n m, wall n m ≤ ℒ n
  /-- A zero normal carries no wall elements. -/
  zero_normal : ∀ n, wall n 0 = ⊥
  /-- A normal not annihilating the geometric degree carries no wall elements. -/
  nontangent : ∀ n m, m (ρ n) ≠ 0 → wall n m = ⊥
  /-- Nonzero integral rescaling leaves the wall submodule unchanged. -/
  rescale : ∀ n m (c : ℤ), c ≠ 0 → wall n (c • m) = wall n m
  /-- The bracket belongs to the space with summed degree and contracted normal. -/
  bracket_mem : ∀ {n n' m m' x y}, x ∈ wall n m → y ∈ wall n' m' →
    ⁅x, y⁆ ∈ wall (n + n') (bracketCharacter ρ n n' m m')

attribute [simp] DirectedWallSpaces.zero_normal DirectedWallSpaces.nontangent

-- Remove integral scalars before negative scalar multiplication normalizes to negation.
attribute [simp↓] DirectedWallSpaces.rescale

namespace DirectedWallSpaces

variable {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} (H : DirectedWallSpaces ρ ℒ)

section KernelComparison

variable {Λ : Type*} [AddCommGroup Λ] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
  (H : DirectedWallSpaces ρ ℒ)

/-- A smaller kernel of the normal permits a larger wall space. -/
theorem wall_le_wall_of_ker_ge (n : Γ) {m μ : Λ →+ ℤ} (hker : μ.ker ≤ m.ker) :
    H.wall n m ≤ H.wall n μ := by
  obtain ⟨a, b, ha, hab⟩ := μ.exists_ne_zero_zsmul_eq_of_ker_le m hker
  rw [← H.rescale n m a ha, hab]
  by_cases hb : b = 0
  · rw [hb, zero_smul, H.zero_normal]
    exact bot_le
  · rw [H.rescale n μ b hb]

/-- Integral normals with the same kernel define the same wall spaces.
In particular a change of coorientation preserves eligible coefficients. -/
theorem wall_eq_of_ker_eq (n : Γ) {m m' : Λ →+ ℤ} (hker : m.ker = m'.ker) :
    H.wall n m = H.wall n m' :=
  le_antisymm (H.wall_le_wall_of_ker_ge n hker.ge) (H.wall_le_wall_of_ker_ge n hker.le)

/-- If `ρ n` lies outside `f.ker ⊓ g.ker`, any wall space with normal annihilating the common kernel
is contained in the wall space with the contracted normal. -/
theorem wall_le_wall_bracketCharacter_of_inf_ker_le (f g m : Λ →+ ℤ) {n : Γ}
    (hn : ρ n ∉ f.ker ⊓ g.ker) (hm : f.ker ⊓ g.ker ≤ m.ker) :
    H.wall n m ≤ H.wall n (bracketCharacter ρ n n f g) := by
  by_cases hmn : m (ρ n) = 0
  · apply H.wall_le_wall_of_ker_ge n
    rw [bracketCharacter_def]
    exact f.ker_zsmul_sub_zsmul_le_of_inf_ker_le g m (ρ n) hn hm hmn
  · simp [hmn]

/-- If `ρ n` lies outside `f.ker ⊓ g.ker`, the sum of the wall spaces
with normals vanishing on the common kernel `f.ker ⊓ g.ker`
is the wall space with the contracted normal. -/
theorem iSup_wall_eq_wall_bracketCharacter_of_notMem_inf_ker (f g : Λ →+ ℤ) {n : Γ}
    (hn : ρ n ∉ f.ker ⊓ g.ker) :
    (⨆ (m : Λ →+ ℤ) (_ : f.ker ⊓ g.ker ≤ m.ker), H.wall n m) =
      H.wall n (bracketCharacter ρ n n f g) := by
  refine le_antisymm
    (iSup₂_le fun m hm => H.wall_le_wall_bracketCharacter_of_inf_ker_le f g m hn hm) ?_
  exact le_iSup₂_of_le (bracketCharacter ρ n n f g)
    (inf_ker_le_ker_bracketCharacter ρ n n f g) le_rfl

end KernelComparison

/-- Directed wall spaces are determined by their wall submodules. -/
@[ext]
theorem ext {H K : DirectedWallSpaces ρ ℒ}
    (h : ∀ n m, H.wall n m = K.wall n m) : H = K := by
  have hw : H.wall = K.wall := funext fun n => funext fun m => h n m
  cases H
  cases K
  congr

/-- The normal of a nonzero wall element annihilates its geometric degree. -/
theorem normal_apply_eq_zero {n : Γ} {m : Λ →+ ℤ} {x : L}
    (hx : x ∈ H.wall n m) (hx0 : x ≠ 0) : m (ρ n) = 0 := by
  by_contra h
  rw [H.nontangent n m h, Submodule.mem_bot] at hx
  exact hx0 hx

/-- Wall elements commute if each normal annihilates the geometric degree of the other element,
`m(ρ(n')) = 0` and `m'(ρ(n)) = 0`: their bracket normal vanishes. The normals need not be
proportional. -/
theorem lie_eq_zero_of_apply_eq_zero {n n' : Γ} {m m' : Λ →+ ℤ} {x y : L}
    (hx : x ∈ H.wall n m) (hy : y ∈ H.wall n' m')
    (hm : m (ρ n') = 0) (hm' : m' (ρ n) = 0) : ⁅x, y⁆ = 0 := by
  have hnormal : bracketCharacter ρ n n' m m' = 0 := by
    ext v
    simp [hm, hm']
  have h := H.bracket_mem hx hy
  rwa [hnormal, H.zero_normal, Submodule.mem_bot] at h

/-- A bracket vanishes if both input normals annihilate its total geometric degree. -/
theorem lie_eq_zero_of_normal_total_eq_zero {n n' : Γ} {m m' : Λ →+ ℤ} {x y : L}
    (hx : x ∈ H.wall n m) (hy : y ∈ H.wall n' m')
    (hm : m (ρ (n + n')) = 0) (hm' : m' (ρ (n + n')) = 0) : ⁅x, y⁆ = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hn := H.normal_apply_eq_zero hx hx0
  have hn' := H.normal_apply_eq_zero hy hy0
  exact H.lie_eq_zero_of_apply_eq_zero hx hy (by simpa [hn] using hm) (by simpa [hn'] using hm')

/-- Wall elements with the same normal commute, including nontangent degrees. -/
theorem lie_eq_zero_of_same_normal {n n' : Γ} {m : Λ →+ ℤ} {x y : L}
    (hx : x ∈ H.wall n m) (hy : y ∈ H.wall n' m) : ⁅x, y⁆ = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have htotal : m (ρ (n + n')) = 0 := by
    simp [H.normal_apply_eq_zero hx hx0, H.normal_apply_eq_zero hy hy0]
  exact H.lie_eq_zero_of_normal_total_eq_zero hx hy htotal htotal

/-- Rationally proportional integral normals give commuting wall elements.
Proportionality is expressed by a common nonzero integral rescaling. -/
theorem lie_eq_zero_of_proportional {n n' : Γ} {m m' : Λ →+ ℤ} {x y : L}
    (hx : x ∈ H.wall n m) (hy : y ∈ H.wall n' m')
    {c d : ℤ} (hc : c ≠ 0) (hd : d ≠ 0) (h : c • m = d • m') : ⁅x, y⁆ = 0 := by
  apply H.lie_eq_zero_of_same_normal (n := n) (n' := n') (m := c • m)
  · simpa only [H.rescale n m c hc] using hx
  · simpa only [h, H.rescale n' m' d hd] using hy

section Tangent

variable {Λ' : Type*} [AddCommMonoid Λ']

/-- Relabel the tangent directions of a directed wall space along an additive homomorphism,
leaving the degrees and the Lie algebra untouched. The geometric direction becomes
`T ∘ ρ` and the wall space with normal `m` is that of the original with normal `m ∘ T`. -/
def mapTangent (T : Λ →+ Λ') :
    DirectedWallSpaces (T.comp ρ) ℒ where
  wall n m := H.wall n (m.comp T)
  wall_le_piece n m := H.wall_le_piece n _
  zero_normal n := H.zero_normal n
  nontangent n m hm := H.nontangent n _ hm
  rescale n m c hc := by
    simpa only [AddMonoidHom.smul_comp] using H.rescale n (m.comp T) c hc
  bracket_mem {n n' m m' x y} hx hy := by
    have hn : bracketCharacter ρ n n' (m.comp T) (m'.comp T) =
        (bracketCharacter (T.comp ρ) n n' m m').comp T :=
      bracketCharacter_comp ρ (T.comp ρ) T rfl rfl m m'
    exact hn ▸ H.bracket_mem hx hy

@[simp]
theorem mapTangent_wall (T : Λ →+ Λ') (n : Γ) (m : Λ' →+ ℤ) :
    (H.mapTangent T).wall n m = H.wall n (m.comp T) := (rfl)

/-- Transporting a normal along `T` and pulling it back along `T⁻¹` returns the original
wall space. -/
theorem mapTangent_wall_comp_symm (T : Λ ≃+ Λ') (n : Γ)
    (m : Λ →+ ℤ) :
    (H.mapTangent (T : Λ →+ Λ')).wall n (m.comp (T.symm : Λ' →+ Λ)) = H.wall n m := by
  rw [mapTangent_wall]
  congr 1
  ext v
  simp

end Tangent

end DirectedWallSpaces

end TauCeti

namespace LinearMap.BilinForm

variable {L : Type*} [AddCommGroup L]

private theorem eq_zero_of_zsmul_eq_zero {m : L →+ ℤ} {a : ℤ} (ha : a ≠ 0) (h : a • m = 0) :
    m = 0 := by
  ext v
  have hv : a * m v = 0 := by simpa using congrArg (fun f : L →+ ℤ ↦ f v) h
  exact (Int.mul_eq_zero.mp hv).resolve_left ha

/-- The integral linear functional `v ↦ β v n` paired with a degree `n : L` by a bilinear form
`β`. For an alternating form it annihilates `n`. -/
def normalOf (β : LinearMap.BilinForm ℤ L) (n : L) : L →+ ℤ :=
  (β.flip n).toAddMonoidHom

@[simp]
theorem normalOf_apply (β : LinearMap.BilinForm ℤ L) (n v : L) :
    β.normalOf n v = β v n :=
  (rfl)

@[simp]
theorem normalOf_add (β : LinearMap.BilinForm ℤ L) (n n' : L) :
    β.normalOf (n + n') = β.normalOf n + β.normalOf n' := by
  ext v
  simp

/-- For an alternating form, `normalOf β n` annihilates `n`. -/
theorem normalOf_self_eq_zero {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt) (n : L) :
    β.normalOf n n = 0 :=
  hβ n

/-- An integral normal `m : L →+ ℤ` is eligible at degree `n` for `β` when `m ≠ 0` and `m` is
rationally proportional over `ℤ` to `normalOf β n`. -/
def IsEligibleNormal (β : LinearMap.BilinForm ℤ L) (n : L) (m : L →+ ℤ) : Prop :=
  m ≠ 0 ∧ ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a • m = b • β.normalOf n

/-- An eligible normal is nonzero. -/
theorem IsEligibleNormal.ne_zero {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    (hm : β.IsEligibleNormal n m) : m ≠ 0 :=
  hm.1

/-- If some normal is eligible at `n`, then `normalOf β n` is nonzero. -/
theorem IsEligibleNormal.normalOf_ne_zero {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    (hm : β.IsEligibleNormal n m) : β.normalOf n ≠ 0 := by
  intro h0
  obtain ⟨a, b, ha, -, hab⟩ := hm.2
  rw [h0, smul_zero] at hab
  exact hm.1 (eq_zero_of_zsmul_eq_zero ha hab)

/-- `normalOf β n` is eligible at `n` whenever it is nonzero. -/
theorem IsEligibleNormal.of_normalOf {β : LinearMap.BilinForm ℤ L} {n : L}
    (hn : β.normalOf n ≠ 0) :
    β.IsEligibleNormal n (β.normalOf n) :=
  ⟨hn, 1, 1, one_ne_zero, one_ne_zero, rfl⟩

/-- Eligibility is unchanged by a nonzero integral rescaling of the normal. -/
@[simp]
theorem isEligibleNormal_zsmul_iff {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    {c : ℤ} (hc : c ≠ 0) :
    β.IsEligibleNormal n (c • m) ↔ β.IsEligibleNormal n m := by
  have hm0 : c • m ≠ 0 ↔ m ≠ 0 :=
    not_congr ⟨eq_zero_of_zsmul_eq_zero hc, fun h ↦ by simp [h]⟩
  refine ⟨fun ⟨hc0, a, b, ha, hb, hab⟩ ↦ ?_, fun ⟨hm, a, b, ha, hb, hab⟩ ↦ ?_⟩
  · refine ⟨hm0.mp hc0, a * c, b, mul_ne_zero ha hc, hb, ?_⟩
    rwa [mul_smul]
  · refine ⟨hm0.mpr hm, a, c * b, ha, mul_ne_zero hc hb, ?_⟩
    rw [smul_comm, hab, mul_smul]

/-- An integral normal is eligible at `n` if and only if it is nonzero and has the same kernel as
`normalOf β n`. -/
theorem isEligibleNormal_iff_ker_eq {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ} :
    β.IsEligibleNormal n m ↔ m ≠ 0 ∧ m.ker = (β.normalOf n).ker := by
  constructor
  · rintro ⟨hm0, a, b, ha, hb, hab⟩
    refine ⟨hm0, AddSubgroup.ext fun v ↦ ?_⟩
    have hv : a * m v = b * β.normalOf n v := by
      simpa using congrArg (fun f : L →+ ℤ ↦ f v) hab
    simp only [AddMonoidHom.mem_ker, normalOf_apply]
    constructor
    · intro hmv
      rw [hmv, mul_zero] at hv
      exact (Int.mul_eq_zero.mp hv.symm).resolve_left hb
    · intro hnv
      simp only [normalOf_apply, hnv, mul_zero] at hv
      exact (Int.mul_eq_zero.mp hv).resolve_left ha
  · rintro ⟨hm0, hker⟩
    obtain ⟨a, b, ha, hab⟩ := (β.normalOf n).exists_ne_zero_zsmul_eq_of_ker_le m hker.ge
    refine ⟨hm0, a, b, ha, fun hb ↦ ?_, hab⟩
    rw [hb, zero_smul] at hab
    exact hm0 (eq_zero_of_zsmul_eq_zero ha hab)

/-- An eligible normal at `n` vanishes exactly where `normalOf β n` does. -/
theorem IsEligibleNormal.apply_eq_zero_iff {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    (hm : β.IsEligibleNormal n m) (v : L) : m v = 0 ↔ β v n = 0 := by
  rw [← AddMonoidHom.mem_ker, (isEligibleNormal_iff_ker_eq.mp hm).2, AddMonoidHom.mem_ker,
    normalOf_apply]

/-- For an alternating form, an eligible normal at `n` annihilates `n`. -/
theorem IsEligibleNormal.apply_self_eq_zero {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt)
    {n : L} {m : L →+ ℤ} (hm : β.IsEligibleNormal n m) :
    m n = 0 :=
  (hm.apply_eq_zero_iff n).mpr (hβ n)

/-- Eligible normals with nonvanishing form pairing contract via `bracketCharacter` to an eligible
normal at the sum degree. -/
theorem IsEligibleNormal.bracketCharacter {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt)
    {n n' : L} {m m' : L →+ ℤ}
    (hm : β.IsEligibleNormal n m) (hm' : β.IsEligibleNormal n' m') (hnn' : β n n' ≠ 0) :
    β.IsEligibleNormal (n + n') (TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m') := by
  obtain ⟨a, b, ha, hb, hab⟩ := hm.2
  obtain ⟨a', b', ha', hb', hab'⟩ := hm'.2
  have hrel : (a * a') • TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m' =
      (b * b' * β n' n) • β.normalOf (n + n') := by
    ext v
    have hmn' : a * m n' = b * β n' n := by
      simpa using congrArg (fun f : L →+ ℤ ↦ f n') hab
    have hm'n : a' * m' n = - (b' * β n' n) := by
      have h0 : a' * m' n = b' * β n n' := by
        simpa using congrArg (fun f : L →+ ℤ ↦ f n) hab'
      rw [h0, ← hβ.neg_eq n' n]
      ring
    have hmv : a * m v = b * β v n := by
      simpa using congrArg (fun f : L →+ ℤ ↦ f v) hab
    have hm'v : a' * m' v = b' * β v n' := by
      simpa using congrArg (fun f : L →+ ℤ ↦ f v) hab'
    simp only [TauCeti.bracketCharacter_apply, AddMonoidHom.coe_id, id_eq,
      AddMonoidHom.zsmul_apply, zsmul_eq_mul, normalOf_add, AddMonoidHom.add_apply,
      normalOf_apply]
    calc
      a * a' * (m n' * m' v - m' n * m v)
        = (a * m n') * (a' * m' v) - (a' * m' n) * (a * m v) := by ring
      _ = (b * β n' n) * (b' * β v n') - (-(b' * β n' n)) * (b * β v n) := by
            rw [hmn', hm'n, hmv, hm'v]
      _ = b * b' * β n' n * (β v n + β v n') := by ring
  have hnorm : β.normalOf (n + n') ≠ 0 := by
    intro h0
    have hn0 : β.normalOf (n + n') n = 0 := by simp [h0]
    simp only [normalOf_add, AddMonoidHom.add_apply, normalOf_apply, hβ n, zero_add] at hn0
    exact hnn' hn0
  have hbc : b * b' * β n' n ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hb hb') fun h0 ↦ hnn' ?_
    rw [← hβ.neg_eq n' n, h0, neg_zero]
  have hchar : TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m' ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hrel
    exact hnorm (eq_zero_of_zsmul_eq_zero hbc hrel.symm)
  exact ⟨hchar, a * a', b * b' * β n' n, mul_ne_zero ha ha', hbc, hrel⟩

end LinearMap.BilinForm
