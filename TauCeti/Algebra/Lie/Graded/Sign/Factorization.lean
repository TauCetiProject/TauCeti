/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.BCHGroup
public import TauCeti.Algebra.Lie.Graded.PositiveDegreeHom
public import TauCeti.Algebra.Lie.Graded.Sign
import TauCeti.Data.SignType.Finite
import TauCeti.GroupTheory.GroupExtension.Factorization

/-!
# Sign factorization at finite degree

An additive character on the grading indices defines three BCH subgroups at each order.
Every element factors uniquely as a product of its positive, zero and negative factors,
in that order. The factors commute with lowering the cutoff. The proof lifts the
factorization through each central truncation kernel, where the group law is addition
of the logarithms. The grading may consist of submodules over any commutative ring with
compatible rational scalars, while the BCH group law uses the rational scalars.

This is the finite-order factorization of T. Bridgeland, *Scattering diagrams, Hall algebras
and stability conditions*, §3.2 ([arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4)).
Adapted from `Mei/Algebra/Lie/BCH/Sign/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The sign-factor naturality lemmas are adapted from `Mei/Algebra/Lie/BCH/Sign/Map.lean` in the
same repository at commit `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author of the map lemmas: Codex.
-/

public section

open scoped DirectSum

namespace TauCeti.PositiveDegrees

open BCHGroup

variable {N R L A : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [AddCommMonoid A] [LinearOrder A] [IsOrderedAddMonoid A]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  (θ : N →+ A)

/-- The subgroup at order `k` whose logarithms are supported in degrees of sign `s`. The BCH
multiplication uses rational scalars, so the sign subalgebra is viewed as a rational Lie
subalgebra, the range of its inclusion with restricted scalars. -/
noncomputable def truncatedSignSubgroup (k : ℕ) (s : SignType) :
    Subgroup (BCHGroup (d.truncatedLie ℒ k)) :=
  ((signSubalgebra (d.truncatedGrading ℒ k) θ s).incl.restrictScalars ℚ).range.bchSubgroup

/-- Finite sign subgroup membership is determined by the sign support of the logarithm. -/
@[simp]
theorem mem_truncatedSignSubgroup {k : ℕ} {s : SignType} {a : BCHGroup (d.truncatedLie ℒ k)} :
    a ∈ d.truncatedSignSubgroup ℒ θ k s ↔ log a ∈ signSubalgebra (d.truncatedGrading ℒ k) θ s := by
  simp [truncatedSignSubgroup]

/-- Lowering the degree cutoff maps each sign subgroup onto the corresponding sign subgroup. -/
@[simp]
theorem map_truncatedSignSubgroup {k l : ℕ} (h : k ≤ l) (s : SignType) :
    (d.truncatedSignSubgroup ℒ θ l s).map (BCHGroup.truncationMap d ℒ h) =
      d.truncatedSignSubgroup ℒ θ k s := by
  ext a
  rw [truncationMap_eq_map, mem_map_map_iff _ fun _ => d.mem_truncatedSignSubgroup ℒ θ,
    map_signSubalgebra (d.truncatedGrading ℒ l) θ (d.truncatedGrading ℒ k) (d.truncationMap ℒ h)
      (d.map_truncationMap_truncatedGrading ℒ h) s, d.mem_truncatedSignSubgroup]

private theorem exp_signDecomposition_log_mem_truncationMap_ker_succ (k : ℕ)
    (a : (BCHGroup.truncationMap d ℒ (Nat.le_succ k)).ker) (s : SignType) :
    exp (signDecomposition (d.truncatedGrading ℒ (k + 1)) θ (log a) s :
        d.truncatedLie ℒ (k + 1)) ∈ (BCHGroup.truncationMap d ℒ (Nat.le_succ k)).ker := by
  have ha := congrArg log (MonoidHom.mem_ker.mp a.property)
  rw [log_truncationMap, log_one] at ha
  have hm := map_signDecomposition (d.truncatedGrading ℒ (k + 1)) θ (d.truncatedGrading ℒ k)
    (d.truncationMap ℒ (Nat.le_succ k)).toLinearMap.toAddMonoidHom
    (fun n _ hx => d.map_truncationMap_truncatedGrading ℒ (Nat.le_succ k) n ▸
      Submodule.mem_map_of_mem hx) (log a) s
  rw [MonoidHom.mem_ker, truncationMap_exp]
  -- The additive map in the sign projection formula is the underlying Lie transition.
  have he : d.truncationMap ℒ (Nat.le_succ k)
      (signDecomposition (d.truncatedGrading ℒ (k + 1)) θ (log a) s :
        d.truncatedLie ℒ (k + 1)) = 0 := by
    simpa only [LinearMap.toAddMonoidHom_coe, LieHom.coe_toLinearMap, ha,
      map_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] using hm
  rw [he, exp_zero]

private theorem bijective_mul_kernelSigns (k : ℕ) :
    let p := BCHGroup.truncationMap d ℒ (Nat.le_succ k)
    let S := d.truncatedSignSubgroup ℒ θ (k + 1)
    Function.Bijective (fun (a : ∀ s, (S s).subgroupOf p.ker) =>
      (a .pos : p.ker) * a .zero * a .neg) := by
  dsimp only
  let p := BCHGroup.truncationMap d ℒ (Nat.le_succ k)
  let S := d.truncatedSignSubgroup ℒ θ (k + 1)
  let 𝒜 := d.truncatedGrading ℒ (k + 1)
  let parts (a : p.ker) := signDecomposition 𝒜 θ (log a)
  let split (a : p.ker) (s : SignType) : (S s).subgroupOf p.ker :=
    ⟨⟨exp (parts a s : d.truncatedLie ℒ (k + 1)),
      d.exp_signDecomposition_log_mem_truncationMap_ker_succ ℒ θ k a s⟩,
      (d.mem_truncatedSignSubgroup ℒ θ).mpr (by simp)⟩
  have hsum (f : ∀ s, (S s).subgroupOf p.ker) :
      log (((f .pos : p.ker) * f .zero * f .neg : p.ker) : BCHGroup (d.truncatedLie ℒ (k + 1))) =
        ∑ s, log ((f s : p.ker) : BCHGroup (d.truncatedLie ℒ (k + 1))) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul,
      log_mul_of_right_mem_truncationMap_ker_succ d ℒ k _ (f .neg : p.ker).property,
      log_mul_of_right_mem_truncationMap_ker_succ d ℒ k _ (f .zero : p.ker).property]
    simp only [SignType.sum_univ, SignType.pos_eq_one, SignType.zero_eq_zero,
      SignType.neg_eq_neg_one]
  refine ⟨?_, ?_⟩
  · intro f g h
    have he (f : ∀ s, (S s).subgroupOf p.ker) (s : SignType) :
        (parts ((f .pos : p.ker) * f .zero * f .neg) s : d.truncatedLie ℒ (k + 1)) =
          log ((f s : p.ker) : BCHGroup (d.truncatedLie ℒ (k + 1))) := by
      let b (t : SignType) : signSubalgebra 𝒜 θ t :=
        ⟨log ((f t : p.ker) : BCHGroup (d.truncatedLie ℒ (k + 1))),
          (d.mem_truncatedSignSubgroup ℒ θ).mp (f t).property⟩
      dsimp only [parts]
      rw [hsum]
      exact signDecomposition_apply_sum 𝒜 θ b s
    funext s
    apply Subtype.ext
    apply Subtype.ext
    exact log.injective ((he f s).symm.trans ((congrArg (fun a =>
      (parts a s : d.truncatedLie ℒ (k + 1))) h).trans (he g s)))
  · intro a
    refine ⟨split a, Subtype.ext (log.injective ?_)⟩
    rw [hsum]
    simpa only [split, log_exp] using sum_signDecomposition 𝒜 θ (log a)

private theorem bijective_mul_truncatedSigns (k : ℕ) :
    Function.Bijective (fun (a : ∀ s, d.truncatedSignSubgroup ℒ θ k s) =>
      (a .pos : BCHGroup (d.truncatedLie ℒ k)) * a .zero * a .neg) := by
  induction k with
  | zero =>
    let : Subsingleton (BCHGroup (d.truncatedLie ℒ 0)) := log.injective.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨1, Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    let S := d.truncatedSignSubgroup ℒ θ (k + 1)
    let p := BCHGroup.truncationMap d ℒ (Nat.le_succ k)
    have hc : p.ker ≤ Subgroup.center _ := by
      intro a ha
      rw [Subgroup.mem_center_iff]
      intro b
      have ha' := log_mem_center_of_mem_truncationMap_ker_succ d ℒ k ha
      have hz := (LieModule.mem_maxTrivSubmodule R _ _ _).mp ha' (log b)
      exact (commute_of_lie_log_eq_zero hz).eq
    have hbottom : Function.Bijective (fun (a :
        (S .pos).map p × (S .zero).map p × (S .neg).map p) =>
        (a.1 : BCHGroup (d.truncatedLie ℒ k)) * a.2.1 * a.2.2) := by
      let equiv (s : SignType) : (S s).map p ≃ d.truncatedSignSubgroup ℒ θ k s :=
        (MulEquiv.subgroupCongr (d.map_truncatedSignSubgroup ℒ θ (Nat.le_succ k) s)).toEquiv
      have hcoe (s) (x : (S s).map p) :
          (equiv s x : BCHGroup (d.truncatedLie ℒ k)) = x :=
        MulEquiv.subgroupCongr_apply _ _
      let e := (SignType.piEquivProd (fun s => (S s).map p)).symm.trans
        (Equiv.piCongrRight equiv)
      simpa only [Function.comp_def, e, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
        SignType.pos_eq_one, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.piEquivProd_symm_apply_pos, SignType.piEquivProd_symm_apply_zero,
        SignType.piEquivProd_symm_apply_neg, hcoe] using ih.comp e.bijective
    have htop := (p.bijective_mul_mul_iff_of_ker_le_center
      (S .pos) (S .zero) (S .neg) hc hbottom).mpr (by
        simpa [Function.comp_def] using (d.bijective_mul_kernelSigns ℒ θ k).comp
          (SignType.piEquivProd (fun s => (S s).subgroupOf p.ker)).symm.bijective)
    simpa [Function.comp_def] using htop.comp (SignType.piEquivProd fun s => S s).bijective

/-- Multiplication identifies the three sign subgroups with the truncated BCH group as sets.
Its inverse extracts the positive, zero and negative factors of a group element. -/
noncomputable def signFactorizationEquiv (k : ℕ) :
    (∀ s, d.truncatedSignSubgroup ℒ θ k s) ≃ BCHGroup (d.truncatedLie ℒ k) :=
  Equiv.ofBijective _ (d.bijective_mul_truncatedSigns ℒ θ k)

/-- The factors are multiplied in positive, zero and negative order. -/
@[simp]
theorem signFactorizationEquiv_apply (k : ℕ) (a : ∀ s, d.truncatedSignSubgroup ℒ θ k s) :
    d.signFactorizationEquiv ℒ θ k a =
      (a .pos : BCHGroup (d.truncatedLie ℒ k)) * a .zero * a .neg := (rfl)

/-- An element in the sign-`s` subgroup has itself as its `s`-factor and identity factors at
the other signs. -/
theorem signFactorizationEquiv_symm_of_mem {k : ℕ} {s : SignType}
    {a : BCHGroup (d.truncatedLie ℒ k)} (ha : a ∈ d.truncatedSignSubgroup ℒ θ k s)
    (t : SignType) :
    ((d.signFactorizationEquiv ℒ θ k).symm a t : BCHGroup (d.truncatedLie ℒ k)) =
      if t = s then a else 1 := by
  have hsingle : (d.signFactorizationEquiv ℒ θ k).symm a = Pi.mulSingle s ⟨a, ha⟩ := by
    apply (d.signFactorizationEquiv ℒ θ k).symm_apply_eq.mpr
    rw [signFactorizationEquiv_apply]
    cases s <;> simp [Pi.mulSingle_eq_of_ne]
  rw [hsingle]
  by_cases h : t = s
  · subst t
    simp
  · simp [h]

/-- The sign factors of a product of positive, zero and negative subgroup elements,
multiplied in that order, are the respective elements. -/
theorem signFactorizationEquiv_symm_mul_of_mem {k : ℕ}
    {a b c : BCHGroup (d.truncatedLie ℒ k)}
    (ha : a ∈ d.truncatedSignSubgroup ℒ θ k .pos)
    (hb : b ∈ d.truncatedSignSubgroup ℒ θ k .zero)
    (hc : c ∈ d.truncatedSignSubgroup ℒ θ k .neg) (t : SignType) :
    ((d.signFactorizationEquiv ℒ θ k).symm (a * b * c) t : BCHGroup (d.truncatedLie ℒ k)) =
      match t with
      | .pos => a
      | .zero => b
      | .neg => c := by
  let parts := (SignType.piEquivProd fun s => ↥(d.truncatedSignSubgroup ℒ θ k s)).symm
    (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)
  have he : (d.signFactorizationEquiv ℒ θ k).symm (a * b * c) = parts :=
    (d.signFactorizationEquiv ℒ θ k).symm_apply_eq.mpr (by simp [parts])
  rw [he]
  cases t <;> simp [parts]

/-- The three factors of the identity at finite order are identities. -/
@[simp]
theorem signFactorizationEquiv_symm_one (k : ℕ) :
    (d.signFactorizationEquiv ℒ θ k).symm 1 = 1 := by
  funext s
  apply Subtype.ext
  simpa using d.signFactorizationEquiv_symm_of_mem ℒ θ
    ((d.truncatedSignSubgroup ℒ θ k s).one_mem) s

/-- A homomorphism preserving each sign subgroup carries sign factors to sign factors. -/
theorem signFactorizationEquiv_symm_natural {L' : Type*} [LieRing L'] [LieAlgebra R L']
    [LieAlgebra ℚ L'] [IsScalarTower ℚ R L'] {ℳ : N → Submodule R L'}
    [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]
    {k l : ℕ} (φ : BCHGroup (d.truncatedLie ℒ l) →* BCHGroup (d.truncatedLie ℳ k))
    (hφ : ∀ t, Set.MapsTo φ (d.truncatedSignSubgroup ℒ θ l t)
      (d.truncatedSignSubgroup ℳ θ k t))
    (a : BCHGroup (d.truncatedLie ℒ l)) (s : SignType) :
    φ ((d.signFactorizationEquiv ℒ θ l).symm a s : BCHGroup (d.truncatedLie ℒ l)) =
      ((d.signFactorizationEquiv ℳ θ k).symm (φ a) s : BCHGroup (d.truncatedLie ℳ k)) := by
  let b := (d.signFactorizationEquiv ℒ θ l).symm a
  let c (t : SignType) : d.truncatedSignSubgroup ℳ θ k t := ⟨φ (b t), hφ t (b t).property⟩
  have he : c = (d.signFactorizationEquiv ℳ θ k).symm (φ a) := by
    apply (d.signFactorizationEquiv ℳ θ k).eq_symm_apply.mpr
    have hb := congrArg φ ((d.signFactorizationEquiv ℒ θ l).apply_symm_apply a)
    simpa only [signFactorizationEquiv_apply, c, b, map_mul] using hb
  exact congrArg (fun x => (x s : BCHGroup (d.truncatedLie ℳ k))) he

/-- Taking a sign factor commutes with lowering the degree cutoff. -/
@[simp]
theorem truncationMap_signFactorizationEquiv_symm {k l : ℕ} (h : k ≤ l)
    (a : BCHGroup (d.truncatedLie ℒ l)) (s : SignType) :
    BCHGroup.truncationMap d ℒ h
        ((d.signFactorizationEquiv ℒ θ l).symm a s : BCHGroup (d.truncatedLie ℒ l)) =
      ((d.signFactorizationEquiv ℒ θ k).symm
        (BCHGroup.truncationMap d ℒ h a) s : BCHGroup (d.truncatedLie ℒ k)) := by
  refine d.signFactorizationEquiv_symm_natural ℒ θ (BCHGroup.truncationMap d ℒ h) ?_ a s
  intro t x hx
  rw [← d.map_truncatedSignSubgroup ℒ θ h t]
  exact Subgroup.mem_map_of_mem _ hx

/-- Degree-preserving graded Lie maps commute with the finite sign factors. -/
@[simp]
theorem map_signFactorizationEquiv_symm {L' : Type*} [LieRing L'] [LieAlgebra R L']
    [LieAlgebra ℚ L'] [IsScalarTower ℚ R L'] {ℳ : N → Submodule R L'}
    [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    {k : ℕ} (g : BCHGroup (d.truncatedLie ℒ k)) (t : SignType) :
    BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
        ((d.signFactorizationEquiv ℒ θ k).symm g t : BCHGroup (d.truncatedLie ℒ k)) =
      ((d.signFactorizationEquiv ℳ θ k).symm
        (BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
          g) t : BCHGroup (d.truncatedLie ℳ k)) := by
  let F := BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
  have hf (n) (y) (hy : y ∈ d.truncatedGrading ℒ k n) :
      f.truncatedMap k (PositiveDegreeMap.id_modulus k).le y ∈ d.truncatedGrading ℳ k n := by
    simpa only [PositiveDegreeMap.id_apply] using
      f.truncatedMap_mem k (PositiveDegreeMap.id_modulus k).le hy
  refine d.signFactorizationEquiv_symm_natural ℒ θ F ?_ g t
  intro u x hx
  apply (d.mem_truncatedSignSubgroup ℳ θ).mpr
  rw [BCHGroup.log_map, LieHom.restrictScalars_apply]
  exact map_mem_signSubalgebra (d.truncatedGrading ℒ k) θ
    (d.truncatedGrading ℳ k)
    (f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).toLinearMap.toAddMonoidHom hf
    ((d.mem_truncatedSignSubgroup ℒ θ).mp hx)

end TauCeti.PositiveDegrees
