/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Filtration
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.IwahoriFiltration

/-!
# The Iwahori filtration of `GL_n`

Let `J` be an ideal contained in the Jacobson radical of a commutative ring `R`, for instance the
maximal ideal of a discrete valuation ring. The filtration `TauCeti.iwahoriFiltration n J` of the
subgroup of matrices in `GL_n(R)` which are upper triangular modulo `J` satisfies the axioms of
`TauCeti.ADLV.IsIwahoriFiltration`, for every labelling `ν` of the coordinates by a linear order:
`M` consists of the block diagonal matrices for the level sets of `ν`, and `U` and `V` consist of
the block unitriangular matrices for `ν` and for the opposite order. The same holds for the image of
the filtration in `GL_n(S)`, for a ring `S` that contains `R`, such as its fraction field.

The labelling need not be monotone. So `M` runs over all Levi subgroups which contain the diagonal
matrices, and `U` and `V` over the unipotent radicals of all pairs of opposite parabolic subgroups
with Levi subgroup `M`, whatever their position relative to the upper triangular matrices.

## Main results

* `TauCeti.ADLV.isIwahoriFiltration_iwahoriFiltration`: the axioms over the ring `R`.
* `TauCeti.ADLV.isIwahoriFiltration_map_iwahoriFiltration`: the axioms over a ring containing `R`.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. **146** (2010), 1339–1382, §2 and §6, for the use of such
  filtrations.
-/

public section

open Matrix OrderDual

namespace TauCeti.ADLV

variable {R : Type*} [CommRing R] {n : ℕ} {J : Ideal R} {α : Type*} [LinearOrder α]

/-- The block diagonal matrices normalize the block unitriangular ones. -/
private theorem leviSubgroup_le_normalizer_unitriangularSubgroup (ν : Fin n → α) :
    leviSubgroup ν R ≤ Subgroup.normalizer (unitriangularSubgroup ν R : Set (GL (Fin n) R)) :=
  leviSubgroup_le_blockTriangularGroup.trans
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup R ν)

omit [LinearOrder α] in
/-- The block diagonal matrices for the opposite order. -/
private theorem leviSubgroup_toDual (ν : Fin n → α) :
    leviSubgroup (toDual ∘ ν) R = leviSubgroup ν R := by
  ext g
  simp

/-- An element of the first step of the filtration which is block unitriangular lies in the
step `1`. -/
private theorem mem_iwahoriFiltration_one {ν : Fin n → α} {g : GL (Fin n) R}
    (hg : g ∈ unitriangularSubgroup ν R ⊓ iwahoriFiltration n J 0) :
    g ∈ iwahoriFiltration n J 1 :=
  mem_iwahoriFiltration_one_of_apply_self hg.2 fun i ↦ by
    simpa using blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup ν).1 hg.1) i i le_rfl

/-- An element of the first step of the filtration is a diagonal matrix modulo the step `1`. -/
private theorem exists_diagonal_inv_mul_mem (hJ : J ≤ Ring.jacobson R) {x : GL (Fin n) R}
    (hx : x ∈ iwahoriFiltration n J 0) :
    ∃ d, GeneralLinearGroup.diagonal d ∈ iwahoriFiltration n J 0 ∧
      (GeneralLinearGroup.diagonal d)⁻¹ * x ∈ iwahoriFiltration n J 1 := by
  have hx' := iwahoriFiltration_zero (R := R) (n := n) (J := J) ▸ hx
  choose d hd using isUnit_diag_of_mem_upperTriangularCongruenceSubgroup hJ hx'
  have hd₀ : GeneralLinearGroup.diagonal d ∈ iwahoriFiltration n J 0 := by
    rw [iwahoriFiltration_zero, mem_upperTriangularCongruenceSubgroup_iff]
    intro i j hij
    simp [hij.ne']
  refine ⟨d, hd₀, mem_iwahoriFiltration_one_of_apply_self (mul_mem (inv_mem hd₀) hx) fun i ↦ ?_⟩
  have h : (GeneralLinearGroup.diagonal d * ((GeneralLinearGroup.diagonal d)⁻¹ * x)).val i i =
      d i := by rw [mul_inv_cancel_left, hd]
  rw [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_mul] at h
  exact (d i).isUnit.mul_left_cancel (h.trans (mul_one _).symm)

/-- An element of the step `r` is a product of its three block parts modulo the step `r + 1`. -/
private theorem exists_inv_mul_mem_iwahoriFiltration (hJ : J ≤ Ring.jacobson R) (ν : Fin n → α)
    {r : ℕ} {x : GL (Fin n) R} (hx : x ∈ iwahoriFiltration n J r) :
    ∃ u ∈ unitriangularSubgroup ν R ⊓ iwahoriFiltration n J r,
      ∃ a ∈ leviSubgroup ν R ⊓ iwahoriFiltration n J r,
        ∃ v ∈ unitriangularSubgroup (toDual ∘ ν) R ⊓ iwahoriFiltration n J r,
          (u * a * v)⁻¹ * x ∈ iwahoriFiltration n J (r + 1) := by
  obtain rfl | hr := eq_or_ne r 0
  · -- for `r = 0` the diagonal part of `x` suffices
    obtain ⟨d, hd, h⟩ := exists_diagonal_inv_mul_mem hJ hx
    exact ⟨1, one_mem _, _, ⟨diagGL_mem_leviSubgroup ν d, hd⟩, 1, one_mem _,
      by rwa [one_mul, mul_one]⟩
  · -- for `r ≠ 0` add the identity to the block parts of `x - 1`
    have hz := mem_iwahoriFiltration_iff.1 hx
    have key (s : Fin n → Fin n → Prop) [∀ i j, Decidable (s i j)] :
        ∃ g ∈ iwahoriFiltration n J r,
          g.val = 1 + Matrix.of fun i j ↦ if s i j then (x.val - 1) i j else 0 :=
      exists_mem_iwahoriFiltration_coe_eq_one_add hJ hr fun i j ↦ by
        rw [Matrix.of_apply]
        split_ifs
        exacts [hz i j, zero_mem _]
    obtain ⟨u, hu, hu'⟩ := key fun i j ↦ ν i < ν j
    obtain ⟨a, ha, ha'⟩ := key fun i j ↦ ν i = ν j
    obtain ⟨v, hv, hv'⟩ := key fun i j ↦ ν j < ν i
    have hx' : x.val = u.val + a.val + v.val - (1 + 1) := by
      ext i j
      rw [hu', ha', hv']
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
      rcases lt_trichotomy (ν i) (ν j) with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    refine ⟨u, ⟨?_, hu⟩, a, ⟨?_, ha⟩, v, ⟨?_, hv⟩, inv_mul_mem_iwahoriFiltration
      (antitone_iwahoriFiltration r.zero_le (mul_mem (mul_mem hu ha) hv)) fun i j ↦ ?_⟩
    · refine (mem_unitriangularSubgroup ν).2 (blockUnitriangular_iff_forall_le.2 fun i j hij ↦ ?_)
      simp [hu', hij.not_gt]
    · refine (mem_leviSubgroup ν).2 fun i j hij ↦ ?_
      simp [ha', hij, Matrix.one_apply_ne (ne_of_apply_ne ν hij)]
    · refine (mem_unitriangularSubgroup _).2 (blockUnitriangular_iff_forall_le.2 fun i j hij ↦ ?_)
      simp [hv', (toDual_le_toDual.1 hij).not_gt]
    · -- the error consists of products of two factors with entries in the step `r`
      have h : x.val - (u * a * v).val =
          -((u.val - 1) * (a.val - 1) + ((u * a).val - 1) * (v.val - 1)) := by
        rw [hx', Units.val_mul, Units.val_mul]
        noncomm_ring
      have hr : r + 1 ≤ r + r := by omega
      have hmem {g h : GL (Fin n) R} (hg : g ∈ iwahoriFiltration n J r)
          (hh : h ∈ iwahoriFiltration n J r) :
          ((g.val - 1) * (h.val - 1)) i j ∈ J ^ ⌈((r + 1 : ℕ) + i - j : ℚ) / n⌉₊ :=
        Ideal.pow_le_pow_right (by gcongr) (sub_one_mul_sub_one_apply_mem hg hh i j)
      rw [h, Matrix.neg_apply, Matrix.add_apply]
      exact neg_mem (add_mem (hmem hu ha) (hmem (mul_mem hu ha) hv))

/-- **The Iwahori filtration of `GL_n(R)`.** -/
theorem isIwahoriFiltration_iwahoriFiltration (hJ : J ≤ Ring.jacobson R) (ν : Fin n → α) :
    IsIwahoriFiltration (iwahoriFiltration n J) (leviSubgroup ν R) (unitriangularSubgroup ν R)
      (unitriangularSubgroup (toDual ∘ ν) R) where
  antitone := antitone_iwahoriFiltration
  conj_mem _ _ hg _ hx := conj_mem_iwahoriFiltration hg hx
  commutator_left_mem r _ hu _ hx := add_comm 1 r ▸
    commutatorElement_mem_iwahoriFiltration (mem_iwahoriFiltration_one hu) hx
  commutator_right_mem r _ hv _ hx := add_comm 1 r ▸
    commutatorElement_mem_iwahoriFiltration (mem_iwahoriFiltration_one hv) hx
  exists_inv_mul_mem _ _ hx := exists_inv_mul_mem_iwahoriFiltration hJ ν hx
  le_normalizer_left := leviSubgroup_le_normalizer_unitriangularSubgroup ν
  le_normalizer_right := leviSubgroup_toDual (R := R) ν ▸
    leviSubgroup_le_normalizer_unitriangularSubgroup (toDual ∘ ν)

/-- **The Iwahori filtration of `GL_n(S)`**, for an extension `S` of `R`. -/
theorem isIwahoriFiltration_map_iwahoriFiltration {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (hJ : J ≤ Ring.jacobson R) (ν : Fin n → α) :
    IsIwahoriFiltration (fun r ↦ (iwahoriFiltration n J r).map (GeneralLinearGroup.map f))
      (leviSubgroup ν S) (unitriangularSubgroup ν S) (unitriangularSubgroup (toDual ∘ ν) S) := by
  have hM : (leviSubgroup ν S).comap (GeneralLinearGroup.map f) = leviSubgroup ν R := by
    ext g
    simp [map_eq_zero_iff f hf]
  refine .map ?_ (leviSubgroup_le_normalizer_unitriangularSubgroup ν)
    (leviSubgroup_toDual (R := S) ν ▸
      leviSubgroup_le_normalizer_unitriangularSubgroup (toDual ∘ ν))
  rw [hM, comap_generalLinearGroupMap_unitriangularSubgroup _ hf,
    comap_generalLinearGroupMap_unitriangularSubgroup _ hf]
  exact isIwahoriFiltration_iwahoriFiltration hJ ν

end TauCeti.ADLV
