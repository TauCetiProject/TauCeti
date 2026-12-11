/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading
import TauCeti.QuantumGroups.HalfAlgebra.Serre.RankOne
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Strings
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Least-height vectors in the Serre kernel

At a generic parameter the pullback of Lusztig's form to the Serre half has orthogonal
multidegrees. Hence the kernel of the map to Lusztig's half has homogeneous components.
A nonzero homogeneous vector of least height in this kernel has height at least two,
and both skew derivatives at every simple root kill it. Its degree pairs nonpositively
with every simple coroot, by local nilpotence on the subalgebra of adjoint strings and
the rank-one lowering formula.

The rank-one argument follows I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles
of bosonizations of Nichols algebras of diagonal type*, J. Algebra 323 (2010),
Lemmas 4.30–4.31 and 6.5.
-/

public section

open scoped DirectSum

noncomputable section

namespace TauCeti

open _root_.DirectSum Finsupp

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
  {D : CartanDatum I X Y} {q : K}

local notation "H" => HalfSerre D q
local notation "G" => halfSerreGradedPiece D q
local notation "π" => _root_.GradedAlgebra.proj G
local notation "σ" => GradedAlgebra.rescale G

variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

local notation "p" => halfSerreToHalf D q hfac

/-- Lusztig's form pulled back along the comparison from the Serre presentation. -/
private def serreForm : LinearMap.BilinForm K H :=
  (halfPairing _ _).comp (p).toLinearMap (p).toLinearMap

private theorem serreForm_rescale (φ : AddChar (I →₀ ℕ) K) (x y : H) :
    serreForm hfac (σ φ x) y = serreForm hfac x (σ φ y) := by
  obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q x
  obtain ⟨y, rfl⟩ := halfSerreMk_surjective D q y
  simp only [← GradedAlgHom.coe_toAlgHom, rescale_halfSerreGradedPiece, serreForm,
    LinearMap.BilinForm.comp_apply, AlgHom.toLinearMap_apply, halfSerreScale_halfSerreMk,
    halfSerreToHalf_halfSerreMk, halfPairing_halfMk]
  exact freePairing_freeHalfScale_left _ _ _ _

private theorem serreForm_eq_zero_of_degree_ne (hq : IsGenericQuantumParameter q)
    {ν μ : I →₀ ℕ} (hne : ν ≠ μ) {x y : H} (hx : x ∈ G ν) (hy : y ∈ G μ) :
    serreForm hfac x y = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ν j ≠ μ j := by
    by_contra! h
    exact hne (Finsupp.ext h)
  let φ := (AddChar.toMonoidHomEquiv.symm (powersHom K q)).compAddMonoidHom (Finsupp.applyAddHom j)
  let s : Module.End K H := (σ φ).toAlgHom.toLinearMap
  have hs : LinearMap.IsAdjointPair (serreForm hfac) (serreForm hfac) s s :=
    serreForm_rescale hfac φ
  have hn : φ ν ≠ φ μ := hq.pow_injective.ne hj
  have heigen {κ : I →₀ ℕ} {a : H} (ha : a ∈ G κ) : a ∈ s.eigenspace (φ κ) :=
    Module.End.mem_eigenspace_iff.mpr (GradedAlgebra.rescale_of_mem _ _ ha)
  exact hs.apply_eq_zero_of_mem_genEigenspace (sub_ne_zero.mpr hn).isUnit
    (Module.End.eigenspace_le_genEigenspace (k := 1) zero_lt_one (heigen hx))
    (Module.End.eigenspace_le_genEigenspace (k := 1) zero_lt_one (heigen hy))

private theorem serreForm_proj_left (hq : IsGenericQuantumParameter q)
    {ν : I →₀ ℕ} (x : H) {y : H} (hy : y ∈ G ν) :
    serreForm hfac (π ν x) y = serreForm hfac x y := by
  induction x using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | @homogeneous μ x =>
    rcases eq_or_ne μ ν with rfl | hne
    · rw [GradedAlgebra.proj_of_mem_same x.property]
    · rw [GradedAlgebra.proj_of_mem_ne x.property hne, map_zero, LinearMap.zero_apply,
        serreForm_eq_zero_of_degree_ne hfac hq hne x.property hy]

/-- At a generic parameter the kernel of the comparison to Lusztig's half is homogeneous. -/
theorem isHomogeneous_ker_halfSerreToHalf (hq : IsGenericQuantumParameter q) :
    SetLike.IsHomogeneous G (LinearMap.ker (p).toLinearMap) := by
  intro ν x hx
  have hx₀ : p x = 0 := hx
  suffices p (π ν x) = 0 from this
  apply (halfPairing_nondegenerate _ _).1
  intro z
  obtain ⟨y, rfl⟩ := halfSerreToHalf_surjective D q hfac z
  -- It suffices to test against homogeneous vectors in the Serre presentation.
  suffices serreForm hfac (π ν x) y = 0 from this
  induction y using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | add y z hy hz => rw [map_add, hy, hz, add_zero]
  | @homogeneous μ y =>
    rcases eq_or_ne ν μ with rfl | hne
    · rw [serreForm_proj_left hfac hq x y.property]
      simp [serreForm, hx₀]
    · exact serreForm_eq_zero_of_degree_ne hfac hq hne (GradedAlgebra.proj_mem G ν x) y.property

private theorem degree_add_one_of_skew_proj_ne_zero (hq : IsGenericQuantumParameter q)
    (i : I) (f : H →ₗ[K] H)
    (hcov : ∀ c x, f (halfSerreScale D q c x) = c i • halfSerreScale D q c (f x))
    {ν μ : I →₀ ℕ} {x : H} (hx : x ∈ G ν) (hμ : π μ (f x) ≠ 0) :
    ν.degree = μ.degree + 1 := by
  let φ : AddChar (I →₀ ℕ) K :=
    (AddChar.toMonoidHomEquiv.symm (powersHom K q)).compAddMonoidHom Finsupp.degree
  have he := hcov (fun j => φ (single j 1)) x
  simp only [← rescale_halfSerreGradedPiece, GradedAlgHom.coe_toAlgHom,
    GradedAlgebra.rescale_of_mem _ _ hx, map_smul] at he
  have hp := congrArg (π μ) he
  simp only [map_smul, _root_.GradedAlgebra.proj_apply, GradedAlgebra.decompose_rescale,
    Submodule.coe_smul, smul_smul, φ, AddChar.compAddMonoidHom_apply,
    AddChar.toMonoidHomEquiv_symm_apply, powersHom_apply, toAdd_ofAdd,
    degree_single, pow_one, ← pow_succ'] at hp
  exact hq.pow_injective ((smul_left_injective K hμ) hp)

private theorem eq_zero_of_degree_lt_two {ν : I →₀ ℕ} {x : H}
    (hx : x ∈ G ν) (hdeg : ν.degree < 2) (hker : p x = 0) : x = 0 := by
  rcases Nat.eq_zero_or_pos ν.degree with hzero | hpos
  · obtain rfl : ν = 0 := (Finsupp.degree_eq_zero_iff ν).mp hzero
    rw [halfSerreGradedPiece_zero] at hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simpa using congrArg (halfAugmentation _ _) hker
  have hone : ν.degree = 1 := by omega
  have hsingle : ν ∈ Set.range (fun j : I => single j (1 : ℕ)) := by
    rwa [Finsupp.range_single_one]
  obtain ⟨i, rfl⟩ := hsingle
  rw [halfSerreGradedPiece, SerrePresentation.gradedPiece, GradedAlgebra.wordSpan_single_one] at hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have ha := congrArg (fun y => halfPairing _ _ y (halfGenerator _ _ i)) hker
  have ha₀ : a = 0 := by simpa using ha
  simp [ha₀]

private theorem exists_minimal_graded_kernel (hq : IsGenericQuantumParameter q)
    (hf : ¬ Function.Injective p) :
    ∃ (ν : I →₀ ℕ) (x : H), x ∈ G ν ∧ x ≠ 0 ∧ p x = 0 ∧
      ∀ (μ : I →₀ ℕ) (y : H), μ.degree < ν.degree → y ∈ G μ → p y = 0 → y = 0 := by
  classical
  have hnonempty : ∃ z, p z = 0 ∧ z ≠ 0 := by
    by_contra! h
    exact hf ((injective_iff_map_eq_zero (p).toLinearMap).mpr h)
  obtain ⟨z, hz, hz₀⟩ := hnonempty
  let P (n : ℕ) := ∃ (ν : I →₀ ℕ) (x : H), ν.degree = n ∧ x ∈ G ν ∧ x ≠ 0 ∧ p x = 0
  have hex : ∃ n, P n := by
    by_contra! h
    apply hz₀
    rw [← sum_support_decompose G z]
    exact Finset.sum_eq_zero fun ν _ => by
      by_contra! hν
      exact h ν.degree ⟨ν, π ν z, rfl, GradedAlgebra.proj_mem G ν z, hν,
        isHomogeneous_ker_halfSerreToHalf hfac hq ν hz⟩
  obtain ⟨ν, x, hν, hx, hn, hfx⟩ := Nat.find_spec hex
  refine ⟨ν, x, hx, hn, hfx, fun μ y hlt hy hfy => ?_⟩
  by_contra hy₀
  exact Nat.find_min hex (hν ▸ hlt) ⟨μ, y, rfl, hy, hy₀, hfy⟩

private theorem weight_nonpos_of_skew_eq_zero {i : I}
    (ht : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {ν : I →₀ ℕ} {x : H} (hx : x ∈ G ν) (hn : x ≠ 0)
    (hL : halfSerreRemove D q hfac i x = 0) (hR : halfSerreRemoveRight D q hfac i x = 0) :
    Finsupp.weight (D.cartan i) ν ≤ 0 := by
  classical
  have hgeom (n : ℕ) : ∑ m ∈ Finset.range (n + 1), cartanBraiding D q i i ^ m ≠ 0 := by
    rw [cartanBraiding_self]
    exact fun h => (ht.pow (by decide : 0 < 2)).pow_ne_one n.succ_pos
      (pow_eq_one_of_geom_sum_eq_zero h)
  have hc : x ∈ halfSerreStringSubalgebra D q i := by
    rw [← Subalgebra.mem_toSubmodule, toSubmodule_halfSerreStringSubalgebra hfac i hgeom]
    exact LinearMap.mem_ker.mpr hR
  obtain ⟨n, hn'⟩ := exists_halfSerreAd_iterate_eq_zero (hfac i) hc
  have hz : ∃ n, (halfSerreAd D q i)^[n] x = 0 := ⟨n, hn' 0⟩
  have hfind : Nat.find hz ≠ 0 := fun h => hn (by simpa [h] using Nat.find_spec hz)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hfind
  let φ : AddChar (I →₀ ℕ) K := (AddChar.toMonoidHomEquiv.symm
    ((Units.coeHom K).comp (zpowersHom Kˣ (Units.mk0 _ ht.ne_zero)))).compAddMonoidHom
      (Finsupp.weight (D.cartan i))
  have hscale : halfSerreScale D q (cartanBraiding D q i) x =
      (q ^ D.symmetrizer i) ^ (Finsupp.weight (D.cartan i) ν) • x := by
    have hchar (j : I) : φ (single j 1) = cartanBraiding D q i j := by
      simp [φ, cartanBraiding_apply, Finsupp.weight_single]
    rw [← funext hchar, ← rescale_halfSerreGradedPiece, GradedAlgHom.coe_toAlgHom,
      GradedAlgebra.rescale_of_mem _ _ hx]
    simp [φ]
  have he := eq_neg_of_halfSerreRemove_eq_zero_of_halfSerreAd_iterate hfac ht hL hscale
    (Nat.find_min hz (by omega : r < Nat.find hz))
    (by simpa only [hr, Nat.succ_eq_add_one] using Nat.find_spec hz)
  omega

/-- If the comparison to Lusztig's half fails to be injective, its kernel contains a nonzero
homogeneous vector of least height. The vector has height at least two, is killed by all left
and right skew derivatives, and its multidegree pairs nonpositively with every simple coroot. -/
theorem exists_halfSerreToHalf_eq_zero_of_not_injective (hq : IsGenericQuantumParameter q)
    (hf : ¬ Function.Injective p) :
    ∃ (ν : I →₀ ℕ) (x : H), x ∈ G ν ∧ x ≠ 0 ∧ p x = 0 ∧
      2 ≤ ν.degree ∧ (∀ i, halfSerreRemove D q hfac i x = 0) ∧
      (∀ i, halfSerreRemoveRight D q hfac i x = 0) ∧
      (∀ i, Finsupp.weight (D.cartan i) ν ≤ 0) ∧
      ∀ (μ : I →₀ ℕ) (y : H), μ.degree < ν.degree → y ∈ G μ → p y = 0 → y = 0 := by
  classical
  obtain ⟨ν, x, hx, hn, hker, hmin⟩ := exists_minimal_graded_kernel hfac hq hf
  have hkill (i : I) (f : H →ₗ[K] H)
      (hcov : ∀ c y, f (halfSerreScale D q c y) = c i • halfSerreScale D q c (f y))
      (hf : p (f x) = 0) : f x = 0 := by
    rw [← sum_support_decompose G (f x)]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_contra! hμ
    have hlt := degree_add_one_of_skew_proj_ne_zero hq i f hcov hx hμ
    exact hμ (hmin μ (π μ (f x)) (by omega) (GradedAlgebra.proj_mem G μ _)
      (isHomogeneous_ker_halfSerreToHalf hfac hq μ hf))
  have hL (i : I) : halfSerreRemove D q hfac i x = 0 :=
    hkill i (halfSerreRemove D q hfac i).toLinearMap (halfSerreRemove_halfSerreScale hfac i) (by
      rw [SigmaDerivation.coe_toLinearMap, ← halfRemove_halfSerreToHalf, hker, map_zero])
  have hR (i : I) : halfSerreRemoveRight D q hfac i x = 0 :=
    hkill i (halfSerreRemoveRight D q hfac i) (halfSerreRemoveRight_halfSerreScale hfac i) (by
      rw [← halfRemoveRight_halfSerreToHalf, hker, map_zero])
  exact ⟨ν, x, hx, hn, hker, le_of_not_gt (fun h => hn (eq_zero_of_degree_lt_two hfac hx h hker)),
    hL, hR, fun i => weight_nonpos_of_skew_eq_zero hfac (hq.pow (D.symmetrizer_pos i)) hx hn
      (hL i) (hR i), hmin⟩

end TauCeti
