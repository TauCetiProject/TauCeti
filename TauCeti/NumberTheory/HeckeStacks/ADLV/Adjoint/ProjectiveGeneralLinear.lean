/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.KottwitzInvariant
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Adjoint.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Basic
import TauCeti.NumberTheory.HeckeStacks.ADLV.Framing

/-!
# Affine Deligne–Lusztig sets of `GL_n` and `PGL_n`

Let `L` be a commutative ring with a `ℤᵐ⁰`-valued valuation `v` and ring of integers `O`, for
instance a discretely valued field. Let `σ` be an endomorphism of `L` which preserves `v`, and let
`J` be a subgroup of `GL_n(O)` which contains the scalar matrices, for instance an Iwahori subgroup,
a parahoric subgroup or `GL_n(O)` itself. This file compares the affine Deligne–Lusztig sets of
`GL_n(L)` at level `J` with those of `PGL_n(L)` at the level of the image of `J`. This is the
reduction to the adjoint group for `GL_n`.

Let `b` and `w` be invertible matrices, with images `b'` and `w'` in `PGL_n(L)`.

* Suppose that the Kottwitz invariants `ord (det b)` and `ord (det w)` agree and that `ord` takes
  all integral values on the units of `L`. Then every component of `GL_n(L) ⧸ J` meets `X_w(b)` in a
  set which the projection maps bijectively onto the part of `X_{w'}(b')` in a component of
  `PGL_n(L) ⧸ J`. The components of the first space are labelled by `ℤ` and those of the second by
  `ℤ / n`. So the projection is not injective: it identifies `g J` with `a g J` for all scalars `a`.
  If the Kottwitz invariants differ, `X_w(b)` is empty.
* The set `X_w(b)` is nonempty if and only if `X_{w'}(b')` is nonempty and the Kottwitz invariants
  of `b` and `w` agree.
* Let `u` be a unit of `L` of order `1`. Then `X_{w'}(b')` is nonempty if and only if
  `X_{u ^ m w}(b)` is nonempty for some integer `m`. This reduces questions on `PGL_n` to questions
  on `GL_n`.

## Main results

* `TauCeti.ADLV.bijOn_PGL_affineDeligneLusztigPoints_inter_flagComponent`: the comparison of one
  component.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_ord_det_eq_and_nonempty_PGL`: nonemptiness
  for `GL_n` in terms of nonemptiness for `PGL_n`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_PGL_nonempty_iff_exists_zpow`: nonemptiness for `PGL_n`
  in terms of nonemptiness for `GL_n`.
* `TauCeti.ADLV.kottwitzHom_eq_of_affineDeligneLusztigPoints_PGL_nonempty`: the Kottwitz obstruction
  to nonemptiness for `PGL_n`.

## References

* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, §2.2.
-/

public section

open Matrix MonoidHom
open scoped MatrixGroups WithZero

namespace TauCeti.ADLV

variable {ι O L : Type*} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing L] [Algebra O L]
  {σ : L →+* L} {v : Valuation L ℤᵐ⁰} {J : Subgroup (GL ι O)} {b w : GL ι L}

/-- The image of `J` in `GL_n(L)`. -/
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) J

/-- The image of `J` in `PGL_n(L)`. -/
local notation "I'" => Subgroup.map ProjGenLinGroup.mk I

/-- **Componentwise comparison for `GL_n` and `PGL_n`.** Suppose that `ord` takes all integral
values on the units of `L`, and let `J` be a subgroup of `GL_n(O)` which contains the scalar
matrices. If the Kottwitz invariants of `b` and `w` agree, then the projection to `PGL_n` induces,
for every integer `a`, a bijection of the part of the affine Deligne–Lusztig set of `b` and `w` at
level `J` in the component with the label `a` and the part of that of the classes of `b` and `w` in
`PGL_n(L)` in the component with the label `a` modulo `n`. If the invariants differ, the affine
Deligne–Lusztig set of `b` and `w` is empty
(`TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_ord_det_eq_and_nonempty_PGL`). -/
theorem bijOn_PGL_affineDeligneLusztigPoints_inter_flagComponent (hv : ∀ x, v (σ x) = v x)
    (hvO : v.Integers O) (hvs : Function.Surjective fun x : Lˣ ↦ v.ord (x : L))
    (hJ : Subgroup.center (GL ι O) ≤ J)
    (hκ : v.ord (b : Matrix ι ι L).det = v.ord (w : Matrix ι ι L).det) (a : ℤ) :
    Set.BijOn ((Subgroup.map ProjGenLinGroup.mk I).quotientMapₑ ProjGenLinGroup.mk
        (Subgroup.le_comap_map _ _))
      (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b w ∩
        flagComponent (GeneralLinearGroup.kottwitzHom v) I (.ofAdd a))
      (affineDeligneLusztigPoints (ProjGenLinGroup.map σ) I' (ProjGenLinGroup.mk b)
          (ProjGenLinGroup.mk w) ∩
        flagComponent (ProjGenLinGroup.kottwitzHom v) I' (.ofAdd (a : ZMod (Fintype.card ι)))) := by
  have ha : (Int.castAddHom (ZMod (Fintype.card ι))).toMultiplicative (.ofAdd a) =
      .ofAdd (a : ZMod (Fintype.card ι)) := by simp
  rw [← ha]
  refine bijOn_quotientMapₑ_affineDeligneLusztigPoints_inter_flagComponent
    (ProjGenLinGroup.mk_comp_map σ) ProjGenLinGroup.mk_surjective (τ := .id _)
    (MonoidHom.ext fun g ↦ GeneralLinearGroup.kottwitzHom_map hv g)
    (ProjGenLinGroup.kottwitzHom_comp_mk v) ((J.map_le_range _).trans
      (GeneralLinearGroup.range_map_le_ker_kottwitzHom hvO.map_le_one))
    (ProjGenLinGroup.ker_mk_inf_ker_kottwitzHom_le_map hvO hJ) ?_ ?_
  · intro m hm
    rw [mem_ker, ← toAdd_eq_zero, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
      Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
    obtain ⟨k, hk⟩ := hm
    obtain ⟨x, hx⟩ := hvs k
    refine ⟨GeneralLinearGroup.scalar ι x, ?_, Multiplicative.toAdd.injective ?_⟩
    · simp [scalar_mem_center]
    · rw [GeneralLinearGroup.toAdd_kottwitzHom_scalar, hk]
      exact congrArg _ hx
  · rw [twistedConjugate_apply, MonoidHom.id_apply, mul_right_comm, inv_mul_cancel, one_mul]
    exact Multiplicative.toAdd.injective (by simpa using hκ)

/-- **Nonemptiness for `GL_n` and for `PGL_n`.** Let `J` be a subgroup of `GL_n(O)` which contains
the scalar matrices. The affine Deligne–Lusztig set of `b` and `w` at level `J` is nonempty if and
only if the Kottwitz invariants of `b` and `w` agree and the affine Deligne–Lusztig set of their
classes in `PGL_n(L)` is nonempty. -/
theorem affineDeligneLusztigPoints_nonempty_iff_ord_det_eq_and_nonempty_PGL
    (hv : ∀ x, v (σ x) = v x) (hvO : v.Integers O) (hJ : Subgroup.center (GL ι O) ≤ J) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b w).Nonempty ↔
      v.ord (b : Matrix ι ι L).det = v.ord (w : Matrix ι ι L).det ∧
        (affineDeligneLusztigPoints (ProjGenLinGroup.map σ) I' (ProjGenLinGroup.mk b)
          (ProjGenLinGroup.mk w)).Nonempty := by
  rw [affineDeligneLusztigPoints_nonempty_iff_twistedConjugate_eq_and_nonempty_map
    (ProjGenLinGroup.mk_comp_map σ) ProjGenLinGroup.mk_surjective (τ := .id _)
    (MonoidHom.ext fun g ↦ GeneralLinearGroup.kottwitzHom_map hv g)
    ((J.map_le_range _).trans
      (GeneralLinearGroup.range_map_le_ker_kottwitzHom hvO.map_le_one))
    (ProjGenLinGroup.ker_mk_inf_ker_kottwitzHom_le_map hvO hJ)
    fun z _ a hz ↦ ⟨1, one_mem _, by simpa using hz⟩]
  simp [mul_right_comm, ← Multiplicative.toAdd.injective.eq_iff]

/-- **Nonemptiness for `PGL_n` in terms of `GL_n`.** Let `J` be a subgroup of `GL_n(O)` which
contains the scalar matrices, and let `u` be a unit of `L` of order `1`. The affine Deligne–Lusztig
set of the classes of `b` and `w` in `PGL_n(L)` at the level of the image of `J` is nonempty if and
only if the affine Deligne–Lusztig set of `b` and `u ^ m * w` in `GL_n(L)` at level `J` is nonempty
for some integer `m`. -/
theorem affineDeligneLusztigPoints_PGL_nonempty_iff_exists_zpow (hvO : v.Integers O)
    (hJ : Subgroup.center (GL ι O) ≤ J) {u : Lˣ} (hu : v.ord (u : L) = 1) :
    (affineDeligneLusztigPoints (ProjGenLinGroup.map σ) I' (ProjGenLinGroup.mk b)
        (ProjGenLinGroup.mk w)).Nonempty ↔
      ∃ m : ℤ, (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
        (GeneralLinearGroup.scalar ι (u ^ m) * w)).Nonempty := by
  rw [affineDeligneLusztigPoints_map_nonempty_iff (ProjGenLinGroup.mk_comp_map σ)
    ProjGenLinGroup.mk_surjective, ProjGenLinGroup.ker_mk,
    GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨?_, fun ⟨m, hm⟩ ↦ ⟨_, ⟨u ^ m, rfl⟩, hm⟩⟩
  rintro ⟨_, ⟨a, rfl⟩, ha⟩
  -- `a` differs from a power of `u` by a unit of `O`, and its scalar matrix lies in `I`
  refine ⟨v.ord (a : L), ?_⟩
  have hz : GeneralLinearGroup.scalar ι (a * (u ^ v.ord (a : L))⁻¹) ∈ I := by
    refine ProjGenLinGroup.ker_mk_inf_ker_kottwitzHom_le_map hvO hJ (Subgroup.mem_inf.2 ⟨?_, ?_⟩)
    · rw [ProjGenLinGroup.ker_mk]
      exact scalar_mem_center _
    · rw [mem_ker, ← toAdd_eq_zero]
      simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, smul_eq_mul,
        GeneralLinearGroup.toAdd_kottwitzHom_scalar, hu]
      ring
  rwa [← affineDeligneLusztigPoints_congr _ b
    (DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.2
      ⟨_, hz, 1, one_mem _, ?_⟩))]
  rw [mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel_right]

/-- **The Kottwitz obstruction for `PGL_n`.** If the affine Deligne–Lusztig set of `b` and `w` in
`PGL_n(L)` at the level of the image of a subgroup of `GL_n(O)` is nonempty, then `b` and `w` have
the same Kottwitz invariant in `ℤ / n`. -/
theorem kottwitzHom_eq_of_affineDeligneLusztigPoints_PGL_nonempty
    (hv : ∀ x, v (σ x) = v x) (hvO : ∀ x, v (algebraMap O L x) ≤ 1) {b w : PGL(ι, L)}
    (h : (affineDeligneLusztigPoints (ProjGenLinGroup.map σ) I' b w).Nonempty) :
    ProjGenLinGroup.kottwitzHom v b = ProjGenLinGroup.kottwitzHom v w := by
  have hI : I' ≤ (ProjGenLinGroup.kottwitzHom v).ker :=
    (Subgroup.map_mono (J.map_le_range _)).trans
      (ProjGenLinGroup.map_mk_range_map_le_ker_kottwitzHom hvO)
  obtain ⟨a, ha⟩ := exists_twistedConjugate_eq_of_nonempty
    (τ := .id _) (MonoidHom.ext fun x ↦ ProjGenLinGroup.kottwitzHom_map hv x) hI h
  rwa [twistedConjugate_apply, MonoidHom.id_apply, mul_right_comm, inv_mul_cancel, one_mul] at ha

end TauCeti.ADLV
