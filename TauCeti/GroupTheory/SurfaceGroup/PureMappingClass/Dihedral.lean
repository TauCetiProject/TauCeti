/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.GroupTheory.SurfaceGroup.Free
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Dihedral
public import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Dihedral representations of punctured torus groups

The orientable surface group `S⁺(1, m + 1)` of a torus with `m + 1` punctures is free on `a`, `b`
and the first `m` peripheral elements. For a unit `u` of a commutative ring `R`, the special
dihedral representation `TauCeti.SurfaceGroup.Orientable.dihedralRep m u` sends `a` to
`diag(u, u⁻¹)`, `b` to `J = !![0, 1; -1, 0]` and the first `m` peripheral elements to `1`; the last
peripheral element goes to `diag(u², u⁻²)`. Its image is the special dihedral group
`TauCeti.dihedralGL ⟨u⟩`, so it lands in `SL₂(R)`, and it is infinite exactly when `u` has infinite
order. Over a field it is absolutely irreducible as soon as `u² ≠ 1`.

Its conjugacy class has finite orbit under every group of automorphisms sending each of the first
`m` peripheral elements to a conjugate, in particular under the pure mapping class group, and for
the once-punctured torus under all automorphisms of the free group `S⁺(1, 1) ≅ F₂`. Indeed, if
`φ` is such an automorphism, the twisted representation `ρ ∘ φ` has the same image as `ρ` and
still kills the first `m` peripheral elements, so it is determined by the pair `(ρ(φ a), ρ(φ b))`,
which generates the image of `ρ`. When `u` has infinite order, the pairs generating
`dihedralGL ⟨u⟩` form finitely many classes under simultaneous conjugation
(`TauCeti.exists_conj_eq_of_closure_pair_eq_dihedralGL`); when `u` has finite order the image is
finite.

So in genus one, rank two already allows representations with finite orbit under the mapping
class group and infinite image, irreducible and with values in `SL₂`. In rank one this cannot
happen in positive genus
(`TauCeti.SurfaceGroup.Orientable.finite_range_of_hasFiniteConjugacyOrbitUnder`).

## Main definitions

* `TauCeti.SurfaceGroup.Orientable.dihedralRep`: the special dihedral representation of
  `S⁺(1, m + 1)`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.range_dihedralRep`: its image is `dihedralGL ⟨u⟩`.
* `TauCeti.SurfaceGroup.Orientable.finite_range_dihedralRep_iff`: the image is finite exactly when
  `u` has finite order.
* `TauCeti.SurfaceGroup.Orientable.isAbsolutelyIrreducible_ofGL_dihedralRep`: over a field and
  for `u² ≠ 1` it is absolutely irreducible.
* `TauCeti.SurfaceGroup.Orientable.hasFiniteConjugacyOrbitUnder_dihedralRep`: its class has
  finite orbit under every group of automorphisms fixing the classes of the first `m` peripheral
  elements.
* `TauCeti.SurfaceGroup.Orientable.hasFiniteConjugacyOrbitUnder_pureMappingClassAut_dihedralRep`:
  in particular under the pure mapping class group, and
  `TauCeti.SurfaceGroup.Orientable.hasFiniteConjugacyOrbitUnder_top_dihedralRep`: for the
  once-punctured torus under all automorphisms.
* `Orientable.exists_hasFiniteConjugacyOrbitUnder_isAbsolutelyIrreducible_not_finite_range`:
  over a field of characteristic zero, every punctured torus group has an absolutely irreducible
  representation into `SL₂` with finite orbit under the pure mapping class group and infinite
  image.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Remark 10.2.1 and Remark 10.2.7.
* I. Biswas, S. Gupta, M. Mj and J. P. Whang, *Surface group representations in `SL₂(ℂ)` with
  finite mapping class orbits*, Geometry & Topology 26 (2022), Theorem B, on representations of
  punctured torus groups in `SL₂(ℂ)` with finite mapping class orbits.
-/

public section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

open Subgroup

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The homomorphism from `S⁺(1, m + 1)` sending `a` to `X`, `b` to `Y` and the first `m`
peripheral elements to `1`. -/
private def pairHom {G : Type*} [Group G] (m : ℕ) (X Y : G) : Orientable 1 (m + 1) →* G :=
  (freeBasis 1 m).lift (Sum.elim (fun _ ↦ X) (Sum.elim (fun _ ↦ Y) fun _ ↦ 1))

section pairHom

variable {G : Type*} [Group G]

private theorem pairHom_freeBasis (X Y : G) (i : Fin 1 ⊕ Fin 1 ⊕ Fin m) :
    pairHom m X Y (freeBasis 1 m i) =
      Sum.elim (fun _ ↦ X) (Sum.elim (fun _ ↦ Y) fun _ ↦ 1) i := by
  simp [pairHom]

@[simp]
private theorem pairHom_a (X Y : G) (i : Fin 1) : pairHom m X Y (a 1 (m + 1) i) = X := by
  simpa using pairHom_freeBasis (m := m) X Y (.inl i)

@[simp]
private theorem pairHom_b (X Y : G) (i : Fin 1) : pairHom m X Y (b 1 (m + 1) i) = Y := by
  simpa using pairHom_freeBasis (m := m) X Y (.inr (.inl i))

@[simp]
private theorem pairHom_peripheral_castSucc (X Y : G) (j : Fin m) :
    pairHom m X Y (peripheral 1 (m + 1) j.castSucc) = 1 := by
  simpa using pairHom_freeBasis (m := m) X Y (.inr (.inr j))

/-- A homomorphism killing the first `m` peripheral elements is determined by its values on `a`
and `b`. -/
private theorem eq_pairHom {σ : Orientable 1 (m + 1) →* G}
    (hσ : ∀ j : Fin m, σ (peripheral 1 (m + 1) j.castSucc) = 1) :
    σ = pairHom m (σ (a 1 (m + 1) 0)) (σ (b 1 (m + 1) 0)) :=
  (freeBasis 1 m).ext_hom _ _ <| by
    rintro (i | i | j)
    · simp [Fin.fin_one_eq_zero i]
    · simp [Fin.fin_one_eq_zero i]
    · simp [hσ]

private theorem pairHom_conj (P X Y : G) :
    pairHom m (P * X * P⁻¹) (P * Y * P⁻¹) = (MulAut.conj P).toMonoidHom.comp (pairHom m X Y) :=
  (freeBasis 1 m).ext_hom _ _ <| by
    rintro (i | i | j) <;> simp

private theorem range_pairHom (X Y : G) : (pairHom m X Y).range = closure {X, Y} := by
  refine le_antisymm ?_ (closure_le _ |>.2 ?_)
  · have hX : X ∈ closure {X, Y} := subset_closure (Set.mem_insert _ _)
    have hY : Y ∈ closure {X, Y} := subset_closure (Set.mem_insert_of_mem _ rfl)
    have h : pairHom m X Y = (closure {X, Y}).subtype.comp (pairHom m ⟨X, hX⟩ ⟨Y, hY⟩) :=
      (freeBasis 1 m).ext_hom _ _ <| by rintro (i | i | j) <;> simp
    rw [h, MonoidHom.range_comp]
    exact map_subtype_le _
  · exact Set.insert_subset_iff.2 ⟨⟨a 1 (m + 1) 0, pairHom_a X Y 0⟩,
      Set.singleton_subset_iff.2 ⟨b 1 (m + 1) 0, pairHom_b X Y 0⟩⟩

end pairHom

/-- **The special dihedral representation** of the punctured torus group `S⁺(1, m + 1)`: `a`
goes to `diag(u, u⁻¹)`, `b` to `J = !![0, 1; -1, 0]`, and the first `m` peripheral elements to
`1` (Landesman–Litt, Remark 10.2.1). -/
def dihedralRep (m : ℕ) (u : Rˣ) : Orientable 1 (m + 1) →* GL (Fin 2) R :=
  pairHom m (diagInvGL u) (transvectionWeylElement zero_ne_one)

variable {u : Rˣ}

@[simp]
theorem dihedralRep_a (i : Fin 1) : dihedralRep m u (a 1 (m + 1) i) = diagInvGL u :=
  pairHom_a _ _ i

@[simp]
theorem dihedralRep_b (i : Fin 1) :
    dihedralRep m u (b 1 (m + 1) i) = transvectionWeylElement zero_ne_one :=
  pairHom_b _ _ i

@[simp]
theorem dihedralRep_peripheral_castSucc (j : Fin m) :
    dihedralRep m u (peripheral 1 (m + 1) j.castSucc) = 1 :=
  pairHom_peripheral_castSucc _ _ j

/-- The last peripheral element goes to `diag(u², u⁻²)`. -/
@[simp]
theorem dihedralRep_peripheral_last :
    dihedralRep m u (peripheral 1 (m + 1) (Fin.last m)) = diagInvGL (u ^ 2) := by
  rw [peripheral_last]
  simp only [map_inv, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, dihedralRep_a,
    dihedralRep_b, dihedralRep_peripheral_castSucc, List.ofFn_const, List.prod_replicate, one_pow,
    mul_one, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_inv_rev, inv_inv,
    inv_one, one_mul]
  -- `J⁻¹ diag(u, u⁻¹)⁻¹ J diag(u, u⁻¹) = J⁻¹ diag(u⁻², u²) J = diag(u², u⁻²)`
  rw [transvectionWeylElement_mul_diagInvGL, ← mul_assoc (diagInvGL u)⁻¹, ← map_inv, ← map_mul,
    inv_mul_eq_iff_eq_mul, transvectionWeylElement_mul_diagInvGL, sq, mul_inv]

/-- The image of the special dihedral representation is the special dihedral group
`dihedralGL ⟨u⟩`. -/
theorem range_dihedralRep : (dihedralRep m u).range = dihedralGL (zpowers u) := by
  rw [dihedralRep, range_pairHom, closure_pair_diagInvGL_transvectionWeylElement]

/-- The special dihedral representation takes values in `SL₂(R)`. -/
theorem det_dihedralRep (γ : Orientable 1 (m + 1)) :
    Matrix.GeneralLinearGroup.det (dihedralRep m u γ) = 1 :=
  det_of_mem_dihedralGL (S := zpowers u) (by rw [← range_dihedralRep (m := m)]; exact ⟨γ, rfl⟩)

/-- The special dihedral representation has finite image exactly when `u` has finite order. -/
theorem finite_range_dihedralRep_iff : Finite (dihedralRep m u).range ↔ IsOfFinOrder u := by
  rw [range_dihedralRep]
  refine ⟨fun _ ↦ ?_, fun hu ↦ ?_⟩
  · have : IsOfFinOrder
        (⟨diagInvGL u, diagInvGL_mem_dihedralGL (mem_zpowers u)⟩ : dihedralGL (zpowers u)) :=
      isOfFinOrder_of_finite _
    exact diagInvGL_injective.isOfFinOrder_iff.1
      ((dihedralGL (zpowers u)).subtype.isOfFinOrder this)
  · have : Finite (zpowers u) := finite_zpowers.2 hu
    exact finite_dihedralGL

/-- **Finite orbits of the special dihedral representations.** The conjugacy class of
`dihedralRep m u` has finite orbit under every group `H` of automorphisms of `S⁺(1, m + 1)`
sending each of the first `m` peripheral elements to a conjugate of itself. -/
theorem hasFiniteConjugacyOrbitUnder_dihedralRep (u : Rˣ)
    {H : Subgroup (MulAut (Orientable 1 (m + 1)))}
    (hH : ∀ φ ∈ H, ∀ j : Fin m,
      IsConj (φ (peripheral 1 (m + 1) j.castSucc)) (peripheral 1 (m + 1) j.castSucc)) :
    HasFiniteConjugacyOrbitUnder H (dihedralRep m u) := by
  by_cases hu : IsOfFinOrder u
  · -- A representation with finite image of a finitely generated group has finite orbit.
    have hfin : (Set.range (dihedralRep m u)).Finite := by
      have := finite_range_dihedralRep_iff (m := m) |>.2 hu
      rw [← MonoidHom.coe_range]
      exact Set.toFinite _
    have : Finite (MonoidHom.mrange (dihedralRep m u)) := by
      rw [← SetLike.coe_sort_coe, MonoidHom.coe_mrange]
      exact hfin.to_subtype
    have : Monoid.FG (Orientable 1 (m + 1)) := Group.fg_iff_monoid_fg.1 inferInstance
    exact hasFiniteConjugacyOrbitUnder_of_finite_range
  -- Every twist `ρ ∘ φ` is conjugate to `pairHom m X Y` for one of finitely many pairs `(X, Y)`.
  let F : Set (GL (Fin 2) R × GL (Fin 2) R) :=
    ⋃ μ ∈ ({u, u⁻¹, -u, -u⁻¹} : Set Rˣ),
      {(diagInvGL μ, transvectionWeylElement zero_ne_one),
        (transvectionWeylElement zero_ne_one, diagInvGL μ),
        (transvectionWeylElement zero_ne_one, diagInvGL μ * transvectionWeylElement zero_ne_one)}
  have hF : F.Finite := Set.Finite.biUnion (Set.toFinite _) fun _ _ ↦ Set.toFinite _
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.2
    ⟨(fun p ↦ pairHom m p.1 p.2) '' F, hF.image _, fun φ hφ ↦ ?_⟩
  -- The twist still kills the first `m` peripheral elements, so it is `pairHom m X Y`.
  have hσp : ∀ j : Fin m,
      (dihedralRep m u).comp φ.toMonoidHom (peripheral 1 (m + 1) j.castSucc) = 1 := fun j ↦ by
    have := (dihedralRep m u).map_isConj (hH φ hφ j)
    rwa [dihedralRep_peripheral_castSucc, isConj_one_left] at this
  have hσ := eq_pairHom hσp
  -- and `X`, `Y` generate the image of `ρ`, which is `dihedralGL ⟨u⟩`.
  have hcl := range_pairHom (m := m) ((dihedralRep m u).comp φ.toMonoidHom (a 1 (m + 1) 0))
    ((dihedralRep m u).comp φ.toMonoidHom (b 1 (m + 1) 0))
  rw [← hσ, MonoidHom.range_comp, MonoidHom.range_eq_top.2 φ.surjective, ← MonoidHom.range_eq_map,
    range_dihedralRep] at hcl
  obtain ⟨P, μ, hμ, h | h | h⟩ := exists_conj_eq_of_closure_pair_eq_dihedralGL hu hcl.symm <;>
    rw [hσ, h.1, h.2, pairHom_conj] <;>
    refine ⟨_, ⟨(_, _), Set.mem_biUnion (x := μ) (by simpa using hμ) (by simp), rfl⟩, P, rfl⟩

/-- The conjugacy class of `dihedralRep m u` has finite orbit under the pure mapping class group
of `S⁺(1, m + 1)`. -/
theorem hasFiniteConjugacyOrbitUnder_pureMappingClassAut_dihedralRep (u : Rˣ) :
    HasFiniteConjugacyOrbitUnder (pureMappingClassAut 1 (m + 1)) (dihedralRep m u) :=
  hasFiniteConjugacyOrbitUnder_dihedralRep u fun _ hφ _ ↦ mem_pureMappingClassAut.1 hφ _

/-- For the once-punctured torus, whose group `S⁺(1, 1)` is free of rank two, the conjugacy class
of `dihedralRep 0 u` has finite orbit under all automorphisms. -/
theorem hasFiniteConjugacyOrbitUnder_top_dihedralRep (u : Rˣ) :
    HasFiniteConjugacyOrbitUnder ⊤ (dihedralRep 0 u) :=
  hasFiniteConjugacyOrbitUnder_dihedralRep u fun _ _ j ↦ j.elim0

section Field

variable {K : Type*} [Field K] {u : Kˣ}

/-- For `u² ≠ 1` the special dihedral representation is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_ofGL_dihedralRep (hu : u ^ 2 ≠ 1) :
    (Representation.ofGL (dihedralRep m u)).IsAbsolutelyIrreducible := by
  by_contra h
  rw [← MonoidHom.hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL
    (K := AlgebraicClosure K) (Fintype.card_fin 2)] at h
  refine MonoidHom.not_hasInvariantLine_of_eq_diagInvGL_of_eq_transvectionWeylElement
    (g := a 1 (m + 1) 0) (h := b 1 (m + 1) 0)
    (μ := Units.map (algebraMap K (AlgebraicClosure K) : K →* AlgebraicClosure K) u)
    (fun h1 ↦ hu ?_) (by simp) (by simp) h
  rw [← map_pow] at h1
  exact Units.map_injective (algebraMap K (AlgebraicClosure K)).injective
    (h1.trans (map_one _).symm)

/-- **Rank two allows infinite image in genus one.** Over a field of characteristic zero, the
group of a torus with `m + 1` punctures has an absolutely irreducible representation into `SL₂`
with finite orbit under the pure mapping class group and infinite image: `dihedralRep m 2`
(Landesman–Litt, Remark 10.2.1). -/
theorem exists_hasFiniteConjugacyOrbitUnder_isAbsolutelyIrreducible_not_finite_range
    [CharZero K] (m : ℕ) :
    ∃ ρ : Orientable 1 (m + 1) →* GL (Fin 2) K,
      HasFiniteConjugacyOrbitUnder (pureMappingClassAut 1 (m + 1)) ρ ∧
        (Representation.ofGL ρ).IsAbsolutelyIrreducible ∧
        (∀ γ, Matrix.GeneralLinearGroup.det (ρ γ) = 1) ∧ ¬Finite ρ.range := by
  have h2 : ¬IsOfFinOrder (Units.mk0 (2 : K) two_ne_zero) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    have h' : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K) := by
      simpa using congrArg Units.val h
    exact (Nat.one_lt_two_pow hn.ne').ne' (Nat.cast_injective h')
  exact ⟨dihedralRep m _, hasFiniteConjugacyOrbitUnder_pureMappingClassAut_dihedralRep _,
    isAbsolutelyIrreducible_ofGL_dihedralRep fun h ↦
      h2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h⟩),
    det_dihedralRep, fun h ↦ h2 (finite_range_dihedralRep_iff.1 h)⟩

end Field

end Orientable

end SurfaceGroup

end TauCeti
