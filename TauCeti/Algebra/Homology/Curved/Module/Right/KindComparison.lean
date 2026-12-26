/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Filtration
public import TauCeti.Algebra.Homology.Curved.Module.Right.FirstKind
public import TauCeti.Algebra.Homology.Curved.Module.Right.GlobalDimension

import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.Homology.DG.Module.Right.Truncation

/-!
# Acyclic modules of the first and second kind at curvature zero

Let `(A, d)` be a DG algebra, regarded as a curved DG algebra of curvature zero. Absolutely
acyclic modules are acyclic, but an acyclic module need not be absolutely acyclic: over the graded
algebra `k[t]/(t²)` with `t` in degree zero and `d = 0`, the periodic complex
`⋯ ⟶ k[t]/(t²) ⟶ k[t]/(t²) ⟶ ⋯` with all differentials multiplication by `t` is acyclic, but it is
not absolutely acyclic, since it is graded-projective and not contractible.

This file proves **Positselski's Theorem 7.8(b)** for right modules: if every graded right
`A`-module has projective dimension `< n`, and either

* `A` vanishes in positive degrees, or
* `A` vanishes in negative degrees and in degree one, and `A⁰` is a semisimple ring,

then the acyclic modules are exactly the absolutely acyclic ones, hence, by Theorem 7.8(a), exactly
the coacyclic and exactly the contraacyclic ones, and the absolute derived category is the derived
category of the first kind.

The proof filters an acyclic module `M` by acyclic submodules whose successive quotients live in
two neighbouring degrees. In the first case these are the canonical truncations `τ^{≤ n} M`. In the
second case they are `Cⁿ ⊕ ⨁_{i > n} Mⁱ`, where `Cⁿ` is an `A⁰`-linear complement of the cycles in
`Mⁿ`. An acyclic module living in two neighbouring degrees is contractible as soon as `A¹ = 0`
(`TauCeti.CurvedDGRightModuleCat.isZero_homotopy_of_acyclic_of_grading_eq_bot`), and the filtration
is convergent, so `M` lies in every triangulated subcategory of the homotopy category which contains
the totalizations of short exact sequences and is closed under countable coproducts and products.
This part of the argument needs no homological dimension.

## Main results

* `TauCeti.CurvedDGRightModuleCat.acyclic_le_of_forall_pos_eq_bot` and
  `TauCeti.CurvedDGRightModuleCat.acyclic_le_of_isSemisimpleRing`: in each of the two cases, the
  acyclic modules lie in every triangulated subcategory as above.
* `TauCeti.CurvedDGRightModuleCat.acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT`,
  `TauCeti.CurvedDGRightModuleCat.acyclic_eq_coacyclic_of_hasProjectiveDimensionLT` and
  `TauCeti.CurvedDGRightModuleCat.acyclic_eq_contraacyclic_of_hasProjectiveDimensionLT`:
  Theorem 7.8(b).
* `AbsoluteDerivedCategory.isEquivalence_toDerived_of_hasProjectiveDimensionLT`: the comparison
  functor from the absolute derived category to the derived category is an equivalence.

## References

* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.6, Theorem 7.8(b).
* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Sections 3.4 and 3.6.
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum MulOpposite

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed and homotopy categories keep the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {h : IsCurvedDGAlgebra 𝒜 d 0} {M : CurvedDGRightModuleCat.{u, u, u} h}

/-! ### Complements of the cycles and lower truncations -/

/-- When `A¹ = 0` and `A⁰` is semisimple, the cycles of degree `k` have a complement in `Mᵏ` which
is stable under `A⁰`. -/
private theorem exists_complement_cycles (h𝒜 : 𝒜 1 = ⊥) [IsSemisimpleRing (𝒜 0)]
    (M : CurvedDGRightModuleCat.{u, u, u} h) (k : ℤ) :
    ∃ C : Submodule R M, (∀ a ∈ 𝒜 0, ∀ x ∈ C, op a • x ∈ C) ∧ C ≤ M.grading k ∧
      (∀ x ∈ C, M.differential x = 0 → x = 0) ∧
        ∀ x ∈ M.grading k, ∃ c ∈ C, M.differential c = M.differential x := by
  -- Regard `M` as a module over `A⁰` by restriction.
  let φ : (𝒜 0)ᵐᵒᵖ →+* Aᵐᵒᵖ := (SetLike.GradeZero.subring 𝒜).subtype.op
  let : Module (𝒜 0)ᵐᵒᵖ M := Module.compHom M φ
  have hsmul (a : (𝒜 0)ᵐᵒᵖ) (x : M) : a • x = op (a.unop : A) • x := rfl
  have : IsScalarTower R (𝒜 0)ᵐᵒᵖ M := ⟨fun r a x ↦ by
    rw [hsmul, hsmul, unop_smul, Submodule.coe_smul, op_smul, smul_assoc]⟩
  let N : Submodule (𝒜 0)ᵐᵒᵖ M :=
    { (M.grading k).toAddSubmonoid with
      smul_mem' := fun a _ hx ↦ op_smul_mem_of_mem_zero a.unop.property hx }
  let Z : Submodule (𝒜 0)ᵐᵒᵖ M :=
    { (LinearMap.ker M.differential).toAddSubmonoid with
      smul_mem' := fun a x hx ↦ LinearMap.mem_ker.2 <| by
        have ha : d (a.unop : A) = 0 := by simpa [h𝒜] using h.map_mem a.unop.property
        rw [hsmul]
        exact M.toDG.isDGRightModule.map_op_smul_eq_zero_of_map_eq_zero ha
          (LinearMap.mem_ker.1 hx) }
  -- By construction, `N` has the elements of `Mᵏ` and `Z` those of the kernel of the differential.
  have mem_N {x : M} : x ∈ N ↔ x ∈ M.grading k := Iff.rfl
  have mem_Z {x : M} : x ∈ Z ↔ M.differential x = 0 := LinearMap.mem_ker
  -- A complement of the cycles of degree `k` inside `Mᵏ`.
  obtain ⟨C, hdisj, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : N ⊓ Z ≤ N)
  have hCN : C ≤ N := hsup ▸ le_sup_right
  refine ⟨C.restrictScalars R, fun a ha x hx ↦ C.smul_mem (op ⟨a, ha⟩) hx,
    fun x hx ↦ mem_N.1 (hCN hx), fun x hx hdx ↦ ?_, fun x hx ↦ ?_⟩
  · exact Submodule.disjoint_def.1 hdisj x (Submodule.mem_inf.2 ⟨hCN hx, mem_Z.2 hdx⟩) hx
  · obtain ⟨z, hz, c, hc, rfl⟩ := Submodule.mem_sup.1 (hsup.ge (mem_N.2 hx))
    exact ⟨c, hc, by rw [map_add, mem_Z.1 (Submodule.mem_inf.1 hz).2, zero_add]⟩

section LowerTruncation

variable {k : ℤ} {C : Submodule R M}

/-- Over a nonnegatively graded algebra, the elements of `M` whose components below degree `k`
vanish and whose component of degree `k` lies in `C` form a right submodule, as soon as `C` is
stable under the degree zero part. -/
private def lowerTruncation (h𝒜 : ∀ p, p < 0 → 𝒜 p = ⊥)
    (hC : ∀ a ∈ 𝒜 0, ∀ x ∈ C, op a • x ∈ C) : Submodule Aᵐᵒᵖ M :=
  (DirectSum.isHomogeneous_truncation M.grading (Set.Ici k) k C).toRightSubmodule 𝒜
    fun e a ha p x hx hxC ↦ by
      rw [DirectSum.mem_truncation_iff_of_mem hx, Set.mem_Ici, not_le] at hxC
      rw [DirectSum.mem_truncation_iff_of_mem (op_smul_mem_of_mem_graded ha hx), Set.mem_Ici,
        not_le]
      rcases lt_trichotomy e 0 with he | rfl | he
      · obtain rfl : a = 0 := by simpa [h𝒜 e he] using ha
        simp
      · rw [add_zero]
        exact ⟨fun hp ↦ by rw [hxC.1 hp, smul_zero], fun hp ↦ hC a ha x (hxC.2 hp)⟩
      · have hx0 (hp : p + e ≤ k) : op a • x = 0 := by rw [hxC.1 (by omega), smul_zero]
        exact ⟨fun hp ↦ hx0 hp.le, fun hp ↦ by rw [hx0 hp.le]; exact zero_mem C⟩

variable {h𝒜 : ∀ p, p < 0 → 𝒜 p = ⊥} {hC : ∀ a ∈ 𝒜 0, ∀ x ∈ C, op a • x ∈ C}

/-- A homogeneous element of degree `p` lies in the lower truncation exactly when it vanishes if
`p < k` and lies in `C` if `p = k`. -/
private theorem mem_lowerTruncation_iff_of_mem {p : ℤ} {x : M} (hx : x ∈ M.grading p) :
    x ∈ lowerTruncation (k := k) h𝒜 hC ↔ (p < k → x = 0) ∧ (p = k → x ∈ C) := by
  rw [lowerTruncation, Submodule.IsHomogeneous.mem_toRightSubmodule,
    DirectSum.mem_truncation_iff_of_mem hx, Set.mem_Ici, not_le]

/-- The lower truncation is homogeneous. -/
private theorem isHomogeneous_lowerTruncation :
    (lowerTruncation (k := k) h𝒜 hC).IsHomogeneous M.grading := by
  rw [lowerTruncation]
  exact Submodule.IsHomogeneous.isHomogeneous_toRightSubmodule _ _ _

/-- The lower truncations grow when the truncation degree decreases. -/
private theorem lowerTruncation_le_lowerTruncation {l : ℤ} {D : Submodule R M}
    {hD : ∀ a ∈ 𝒜 0, ∀ x ∈ D, op a • x ∈ D} (hlk : l < k) :
    lowerTruncation (k := k) h𝒜 hC ≤ lowerTruncation (k := l) h𝒜 hD := by
  rw [lowerTruncation, lowerTruncation,
    Submodule.IsHomogeneous.toRightSubmodule_le_toRightSubmodule]
  exact DirectSum.truncation_le_truncation (Set.Ici_subset_Ici.2 hlk.le) (by simpa using hlk)

/-- The lower truncation is stable under the differential, which raises degrees. -/
private theorem differential_mem_lowerTruncation {x : M}
    (hx : x ∈ lowerTruncation (k := k) h𝒜 hC) :
    M.differential x ∈ lowerTruncation (k := k) h𝒜 hC := by
  simp only [lowerTruncation, Submodule.IsHomogeneous.mem_toRightSubmodule,
    DirectSum.mem_truncation, Set.mem_Ici, not_le] at hx ⊢
  have hzero (p : ℤ) (hp : p ≤ k) : (decompose M.grading (M.differential x) p : M) = 0 := by
    have := M.isCurvedDGRightModule.map_decompose (p - 1) x
    rwa [hx.1 _ (by omega), map_zero, sub_add_cancel, eq_comm] at this
  exact ⟨fun p hp ↦ hzero p hp.le, by rw [hzero k le_rfl]; exact zero_mem C⟩

end LowerTruncation

section Filtration

variable (Q : ObjectProperty (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)))
  [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
  [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))]
  [Q.IsClosedUnderLimitsOfShape (Discrete (ULift.{u} ℕ))] (hQ : totalizations R h ≤ Q)

include hQ

/-- Suppose that the algebra vanishes in degree one. If a module has a convergent filtration by
acyclic submodules in which consecutive stages `F n ⊆ F (n + 1)` differ only in the degrees `e n`
and `e n + 1`, then the module lies in `Q`. -/
private theorem prop_of_acyclic_filtration (h𝒜 : 𝒜 1 = ⊥) {F : ℤ → Submodule Aᵐᵒᵖ M}
    (hF : ∀ n, (F n).IsHomogeneous M.grading) (hd : ∀ n, ∀ x ∈ F n, M.differential x ∈ F n)
    (hmono : Monotone F) (hbot : ∀ p, ∃ n, ∀ x ∈ M.grading p, x ∈ F n → x = 0)
    (htop : ∀ p, ∃ n, ∀ x ∈ M.grading p, x ∈ F n)
    (hac : ∀ n, acyclic R h (DGHomotopyCategory.of R (ofSubmodule (F n) (hF n) (hd n))))
    (e : ℤ → ℤ) (he : ∀ n i, i ≠ e n → i ≠ e n + 1 → ∀ x ∈ M.grading i, x ∈ F (n + 1) → x ∈ F n) :
    Q (DGHomotopyCategory.of R M) := by
  refine prop_of_filtration Q hF hd hmono hQ hbot htop fun n ↦ ?_
  have hinj := closedHom_ofSubmoduleInclusion_injective (hF n) (hd n) (hF (n + 1)) (hd (n + 1))
    (hmono (lt_add_one n).le)
  refine (prop_cone_iff_prop_cokernelObj Q hQ hinj).2 (Q.prop_of_isZero ?_)
  refine isZero_homotopy_of_acyclic_of_grading_eq_bot h𝒜
    ((prop_cone_iff_prop_cokernelObj _ (totalizations_le_acyclic R h) hinj).1
      (prop_cone _ _ (hac n) (hac (n + 1)))) (p := e n) fun i h0 h1 ↦
        cokernelObj_grading_eq_bot _ fun x hx ↦ ?_
  rw [mem_range_closedHom_ofSubmoduleInclusion_iff]
  exact he n i h0 h1 _ ((mem_ofSubmodule_grading_iff _ _ _).1 hx) (SetLike.coe_mem _)

/-- **Acyclic modules over a nonpositively graded DG algebra.** Suppose that the algebra vanishes
in positive degrees. Then every acyclic module lies in every isomorphism-closed triangulated
subcategory of the homotopy category which contains the totalizations of short exact sequences and
is closed under countable coproducts and products. -/
theorem acyclic_le_of_forall_pos_eq_bot (h𝒜 : ∀ p, 0 < p → 𝒜 p = ⊥) : acyclic R h ≤ Q := by
  intro X hX
  obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R X
  -- The canonical truncations of the DG module `M`.
  let F (n : ℤ) : Submodule Aᵐᵒᵖ M := M.toDG.truncLESubmodule h𝒜 n
  have hmem {n p : ℤ} {x : M} (hx : x ∈ M.grading p) :
      x ∈ F n ↔ (n < p → x = 0) ∧ (p = n → M.differential x = 0) :=
    DGRightModuleCat.mem_truncLESubmodule_iff_of_mem (M := M.toDG) hx
  have hF (n : ℤ) : (F n).IsHomogeneous M.grading :=
    DGRightModuleCat.isHomogeneous_truncLESubmodule M.toDG h𝒜 n
  have hd (n : ℤ) : ∀ x ∈ F n, M.differential x ∈ F n := fun x hx ↦
    DGRightModuleCat.differential_mem_truncLESubmodule (M := M.toDG) hx
  refine prop_of_acyclic_filtration Q hQ (h𝒜 1 one_pos) hF hd
    (DGRightModuleCat.truncLESubmodule_mono (M := M.toDG))
    (fun p ↦ ⟨p - 1, fun x hx hxF ↦ ((hmem hx).1 hxF).1 (by omega)⟩)
    (fun p ↦ ⟨p + 1, fun x hx ↦ (hmem hx).2 ⟨by omega, by omega⟩⟩)
    (fun n ↦ acyclic_ofSubmodule (hF n) (hd n) fun p x hx hxF hdx ↦ ?_) id
    fun n i h0 h1 x hx hxF ↦ ?_
  · rcases lt_or_ge n p with hnp | hpn
    · exact ⟨0, zero_mem _, by rw [((hmem hx).1 hxF).1 hnp, map_zero]⟩
    · obtain ⟨y, hy, rfl⟩ := exists_mem_grading_differential_eq_of_acyclic hX hx hdx
      exact ⟨y, (hmem hy).2 ⟨by omega, by omega⟩, rfl⟩
  · simp only [id_eq] at h0 h1
    exact (hmem hx).2 ⟨fun _ ↦ ((hmem hx).1 hxF).1 (by omega), fun hin ↦ absurd hin h0⟩

/-- **Acyclic modules over a nonnegatively graded DG algebra with semisimple degree zero part.**
Suppose that the algebra vanishes in negative degrees and in degree one, and that its degree zero
part is a semisimple ring. Then every acyclic module lies in every isomorphism-closed triangulated
subcategory of the homotopy category which contains the totalizations of short exact sequences and
is closed under countable coproducts and products. -/
theorem acyclic_le_of_isSemisimpleRing (h𝒜 : ∀ p, p < 0 → 𝒜 p = ⊥) (h𝒜₁ : 𝒜 1 = ⊥)
    [IsSemisimpleRing (𝒜 0)] : acyclic R h ≤ Q := by
  intro X hX
  obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R X
  choose C hC hCk hCz hCd using exists_complement_cycles h𝒜₁ M
  -- The submodules `C k ⊕ ⨁_{i > k} Mⁱ`, which increase with `n = -k`.
  let F (n : ℤ) : Submodule Aᵐᵒᵖ M := lowerTruncation (k := -n) h𝒜 (hC (-n))
  have hmem {n p : ℤ} {x : M} (hx : x ∈ M.grading p) :
      x ∈ F n ↔ (p < -n → x = 0) ∧ (p = -n → x ∈ C (-n)) := mem_lowerTruncation_iff_of_mem hx
  have hF (n : ℤ) : (F n).IsHomogeneous M.grading := isHomogeneous_lowerTruncation
  have hd (n : ℤ) : ∀ x ∈ F n, M.differential x ∈ F n := fun x hx ↦
    differential_mem_lowerTruncation hx
  have hmono : Monotone F := fun a b hab ↦ by
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    · exact lowerTruncation_le_lowerTruncation (neg_lt_neg hab)
  refine prop_of_acyclic_filtration Q hQ h𝒜₁ hF hd hmono
    (fun p ↦ ⟨-p - 1, fun x hx hxF ↦ ((hmem hx).1 hxF).1 (by omega)⟩)
    (fun p ↦ ⟨1 - p, fun x hx ↦ (hmem hx).2 ⟨by omega, by omega⟩⟩)
    (fun n ↦ acyclic_ofSubmodule (hF n) (hd n) fun p x hx hxF hdx ↦ ?_) (fun n ↦ -(n + 1))
    fun n i h0 h1 x hx hxF ↦ ?_
  · rcases lt_trichotomy p (-n) with hp | rfl | hp
    · exact ⟨0, zero_mem _, by rw [((hmem hx).1 hxF).1 hp, map_zero]⟩
    · exact ⟨0, zero_mem _, by rw [hCz _ x (((hmem hx).1 hxF).2 rfl) hdx, map_zero]⟩
    · obtain ⟨y, hy, rfl⟩ := exists_mem_grading_differential_eq_of_acyclic hX hx hdx
      rcases eq_or_ne (p - 1) (-n) with hpn | hpn
      · -- In degree `-n` replace `y` by its component in the complement of the cycles.
        rw [hpn] at hy
        obtain ⟨c, hc, hcy⟩ := hCd _ y hy
        exact ⟨c, (hmem (hCk _ hc)).2 ⟨by omega, fun _ ↦ hc⟩, hcy⟩
      · exact ⟨y, (hmem hy).2 ⟨by omega, by omega⟩, rfl⟩
  · exact (hmem hx).2 ⟨fun hi ↦ ((hmem hx).1 hxF).1 (by omega), fun hi ↦ absurd hi (by omega)⟩

end Filtration

section FiniteGlobalDimension

variable (n : ℕ)
  (hn : ∀ V : GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece,
    HasProjectiveDimensionLT V n)
  (h𝒜 : (∀ p, 0 < p → 𝒜 p = ⊥) ∨
    ((∀ p, p < 0 → 𝒜 p = ⊥) ∧ IsSemisimpleRing (𝒜 0) ∧ 𝒜 1 = ⊥))
include hn h𝒜

/-- **Positselski's Theorem 7.8(b) (acyclic vs. absolutely acyclic).** At curvature zero, suppose
that every graded right module has projective dimension `< n`, and that the algebra vanishes either
in positive degrees, or in negative degrees and in degree one with semisimple degree zero part.
Then a module is acyclic if and only if it is absolutely acyclic. -/
theorem acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT :
    acyclic R h = absolutelyAcyclic R h := by
  refine le_antisymm ?_ (absolutelyAcyclic_le_acyclic R h)
  have := isClosedUnderColimitsOfShape_discrete_absolutelyAcyclic_of_hasProjectiveDimensionLT
    (R := R) (h := h) n hn (ULift.{u} ℕ)
  have := isClosedUnderLimitsOfShape_discrete_absolutelyAcyclic_of_hasProjectiveDimensionLT
    (R := R) (h := h) n hn (ULift.{u} ℕ)
  have hQ := totalizations_le_absolutelyAcyclic R h
  rcases h𝒜 with h𝒜 | ⟨h𝒜, _, h𝒜₁⟩
  · exact acyclic_le_of_forall_pos_eq_bot _ hQ h𝒜
  · exact acyclic_le_of_isSemisimpleRing _ hQ h𝒜 h𝒜₁

/-- **Positselski's Theorem 7.8(b) (acyclic vs. coacyclic).** Under the hypotheses of
`acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT`, a module is acyclic if and only if it is
coacyclic. -/
theorem acyclic_eq_coacyclic_of_hasProjectiveDimensionLT : acyclic R h = coacyclic R h :=
  (acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT n hn h𝒜).trans
    (absolutelyAcyclic_eq_coacyclic_of_hasProjectiveDimensionLT n hn)

/-- **Positselski's Theorem 7.8(b) (acyclic vs. contraacyclic).** Under the hypotheses of
`acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT`, a module is acyclic if and only if it is
contraacyclic. -/
theorem acyclic_eq_contraacyclic_of_hasProjectiveDimensionLT : acyclic R h = contraacyclic R h :=
  (acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT n hn h𝒜).trans
    (absolutelyAcyclic_eq_contraacyclic_of_hasProjectiveDimensionLT n hn)

/-- **Positselski's Theorem 7.8(b) (derived categories).** Under the hypotheses of
`acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT`, the comparison functor from the absolute
derived category to the derived category of the first kind is an equivalence. -/
theorem AbsoluteDerivedCategory.isEquivalence_toDerived_of_hasProjectiveDimensionLT :
    (AbsoluteDerivedCategory.toDerived R h).IsEquivalence :=
  (isEquivalence_toDerived_iff R h).2
    (acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT n hn h𝒜).symm

end FiniteGlobalDimension

end TauCeti.CurvedDGRightModuleCat
