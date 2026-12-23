/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Sequential
public import TauCeti.Algebra.Homology.Curved.Module.Right.Submodule

/-!
# Filtrations of curved right modules by curved submodules

Let `⋯ ⊆ F₋₁ ⊆ F₀ ⊆ F₁ ⊆ ⋯` be a filtration of a curved right module `M` by curved submodules which
in each degree is eventually zero on the left and eventually everything on the right. Let `Q` be a
triangulated subcategory of the curved homotopy category which contains the totalizations of short
exact sequences and is closed under countable coproducts and products. If the cone of every
inclusion `Fₙ ⟶ Fₙ₊₁` is in `Q`, then so is `M`
(`TauCeti.CurvedDGRightModuleCat.prop_of_filtration`): each `Fₙ` is the limit of the quotients
`Fₙ / Fₙ₋ₖ`, which are finite iterated extensions, and `M` is the union of the `Fₙ`.

Only closure under products is needed for the first step
(`TauCeti.CurvedDGRightModuleCat.prop_of_cofiltration`), and only closure under coproducts for the
second.

## References

* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Section 3.
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed and homotopy categories keep the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w} {M : CurvedDGRightModuleCat.{u, u, u} h}
  (Q : ObjectProperty (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)))
  [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]

section Cofiltration

variable {X : ℕ → CurvedDGRightModuleCat.{u, u, u} h}
  {s : ∀ k, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X (k + 1)) ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X k)}
  {j : ∀ k, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X k) ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M}

/-- The transition `M / X_{k+1} ⟶ M / X_k` between the cokernels of the maps `j`. -/
private noncomputable def cokernelTransition (hsj : ∀ k, s k ≫ j k = j (k + 1)) (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cokernelObj (j (k + 1))) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cokernelObj (j k)) :=
  cokernelDesc (j (k + 1)) (cokernelπ (j k)) (by
    rw [← hsj, Category.assoc, comp_cokernelπ, Limits.comp_zero])

private theorem cokernelTransition_apply (hsj : ∀ k, s k ≫ j k = j (k + 1)) (k : ℕ) (x : M) :
    closedHom (cokernelTransition hsj k) (closedHom (cokernelπ (j (k + 1))) x) =
      closedHom (cokernelπ (j k)) x := by
  rw [← LinearMap.comp_apply, ← closedHom_comp, cokernelTransition, cokernelπ_cokernelDesc]

/-- A compatible family of homogeneous elements of the cokernels lifts to `M`: beyond a stage at
which `X` maps to zero in the given degree, the lifts are unique. -/
private theorem exists_forall_cokernelπ_eq (hsj : ∀ k, s k ≫ j k = j (k + 1)) {p : ℤ}
    (hj : ∃ k, ∀ x ∈ M.grading p, x ∈ LinearMap.range (closedHom (j k)) → x = 0)
    (y : ∀ k, cokernelObj (j k)) (hy : ∀ k, y k ∈ (cokernelObj (j k)).grading p)
    (hyt : ∀ k, closedHom (cokernelTransition hsj k) (y (k + 1)) = y k) :
    ∃ x : M, ∀ k, closedHom (cokernelπ (j k)) x = y k := by
  obtain ⟨n, hn⟩ := hj
  choose x hx hxy using fun k ↦
    exists_mem_grading_closedHom_eq (closedHom_cokernelπ_surjective (j k)) (hy k)
  have hle (k l : ℕ) (hl : l ≤ k) : closedHom (cokernelπ (j l)) (x k) = y l := by
    induction hl using Nat.decreasingInduction with
    | self => exact hxy k
    | of_succ l _ ih => rw [← cokernelTransition_apply hsj, ih, hyt]
  refine ⟨x n, fun k ↦ ?_⟩
  rcases le_total k n with hk | hk
  · exact hle n k hk
  · rw [← hxy k, ← sub_eq_zero (a := closedHom (cokernelπ (j k)) (x n)), ← map_sub]
    have h0 : x n - x k = 0 := hn _ (sub_mem (hx n) (hx k)) <|
      (closedHom_cokernelπ_eq_zero_iff (j n) _).1 (by rw [map_sub, hxy, hle k n hk, sub_self])
    rw [h0, map_zero]

/-- **Passage to the limit of the quotients of a decreasing filtration.** Let
`⋯ ⟶ X₁ ⟶ X₀ ⟶ M` be a sequence of curved modules over `M`, the images of which in `M` are
eventually zero in each degree. If `Q` contains the totalizations of short exact sequences and is
closed under countable products, and the cokernels of all maps `Xₖ ⟶ M` are in `Q`, then `M` is in
`Q`. -/
theorem prop_of_cofiltration [Q.IsClosedUnderLimitsOfShape (Discrete (ULift.{u} ℕ))]
    (hQ : totalizations R h ≤ Q) (hsj : ∀ k, s k ≫ j k = j (k + 1))
    (hj : ∀ p, ∃ k, ∀ x ∈ M.grading p, x ∈ LinearMap.range (closedHom (j k)) → x = 0)
    (hX : ∀ k, Q (DGHomotopyCategory.of R (cokernelObj (j k)))) :
    Q (DGHomotopyCategory.of R M) := by
  classical
  refine prop_of_sequentialLimit (X := fun k ↦ cokernelObj (j k))
    (t := cokernelTransition hsj) (q := fun k ↦ cokernelπ (j k)) Q hQ
    (fun k ↦ cokernelπ_cokernelDesc _ _ _) (fun k y ↦ ?_) (fun x hx ↦ ?_)
    (fun p y hy hyt ↦ exists_forall_cokernelπ_eq hsj (hj p) y hy hyt) hX
  · obtain ⟨x, rfl⟩ := closedHom_cokernelπ_surjective (j k) y
    exact ⟨_, cokernelTransition_apply hsj k x⟩
  · -- The components of `x` also map to zero in all cokernels, hence vanish.
    rw [← sum_support_decompose M.grading x]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    obtain ⟨k, hk⟩ := hj p
    refine hk _ (SetLike.coe_mem _) ((closedHom_cokernelπ_eq_zero_iff (j k) _).1 ?_)
    have := (isHomogeneous_closedHom (cokernelπ (j k))).map_decompose p x
    rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, hx k, decompose_zero,
      DirectSum.zero_apply, ZeroMemClass.coe_zero] at this
    exact this

end Cofiltration

/-- For an injective closed map `f`, an isomorphism-closed triangulated subcategory containing the
totalizations of short exact sequences contains the cone of `f` exactly when it contains its
cokernel. -/
theorem prop_cone_iff_prop_cokernelObj {N : CurvedDGRightModuleCat.{u, u, u} h}
    (hQ : totalizations R h ≤ Q)
    {f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N}
    (hf : Function.Injective (closedHom f)) :
    Q (DGHomotopyCategory.of R (cone f)) ↔ Q (DGHomotopyCategory.of R (cokernelObj f)) :=
  have : Mono f := ⟨fun a b hab ↦ closedHom_ext fun x ↦ hf <| by
    rw [← LinearMap.comp_apply, ← closedHom_comp, hab, closedHom_comp, LinearMap.comp_apply]⟩
  prop_cone_iff_of_shortExact Q hQ (shortExact_cokernelπ f)

section Filtration

variable {F : ℤ → Submodule Aᵐᵒᵖ M} (hF : ∀ n, (F n).IsHomogeneous M.grading)
  (hd : ∀ n, ∀ x ∈ F n, M.differential x ∈ F n) (hmono : Monotone F)

/-- If the cones of the inclusions of consecutive stages are in `Q`, so are the cones of all
inclusions of stages. -/
private theorem prop_cone_ofSubmoduleInclusion
    (hstep : ∀ n, Q (DGHomotopyCategory.of R (cone (ofSubmoduleInclusion (hF n) (hd n)
      (hF (n + 1)) (hd (n + 1)) (hmono (lt_add_one n).le)))))
    {m n : ℤ} (hmn : m ≤ n) :
    Q (DGHomotopyCategory.of R
      (cone (ofSubmoduleInclusion (hF m) (hd m) (hF n) (hd n) (hmono hmn)))) := by
  have hstep' {a b : ℤ} (hab : b = a + 1) : Q (DGHomotopyCategory.of R (cone
      (ofSubmoduleInclusion (hF a) (hd a) (hF b) (hd b) (hmono (by omega))))) := by
    subst hab
    exact hstep a
  obtain ⟨k, rfl⟩ := Int.le.dest hmn
  induction k with
  | zero =>
    have : IsIso (ofSubmoduleInclusion (hF m) (hd m) (hF (m + (0 : ℕ))) (hd _) (hmono hmn)) :=
      isIso_of_bijective _ ⟨closedHom_ofSubmoduleInclusion_injective _ _ _ _ _, fun x ↦
        (mem_range_closedHom_ofSubmoduleInclusion_iff _ _ _ _ _ x).2
          (hmono (by simp) (SetLike.coe_mem _))⟩
    exact Q.prop_of_isZero (isZero_homotopy_cone_isIso _)
  | succ k ih =>
    have hk : m ≤ m + (k : ℤ) := by omega
    rw [← ofSubmoduleInclusion_comp (hF m) (hd m) (hF (m + k)) (hd _) (hF (m + (k + 1 : ℕ))) (hd _)
      (hmono hk) (hmono (by omega))]
    exact cone_comp_mem_of_isTriangulated Q _ _ (ih hk hstep') (hstep' (by omega))

include hF hd hmono in
/-- **Convergent filtrations.** Let `F` be an increasing filtration of a curved right module `M`,
indexed by the integers, by homogeneous submodules stable under the differential, which in each
degree is zero far to the left and everything far to the right. Let `Q` be an isomorphism-closed
triangulated subcategory of the curved homotopy category which contains the totalizations of short
exact sequences and is closed under countable coproducts and products. If the cones of all
inclusions `F n ⟶ F (n + 1)` are in `Q`, then `M` is in `Q`. -/
theorem prop_of_filtration [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))]
    [Q.IsClosedUnderLimitsOfShape (Discrete (ULift.{u} ℕ))] (hQ : totalizations R h ≤ Q)
    (hbot : ∀ p, ∃ n, ∀ x ∈ M.grading p, x ∈ F n → x = 0)
    (htop : ∀ p, ∃ n, ∀ x ∈ M.grading p, x ∈ F n)
    (hstep : ∀ n, Q (DGHomotopyCategory.of R (cone (ofSubmoduleInclusion (hF n) (hd n)
      (hF (n + 1)) (hd (n + 1)) (hmono (lt_add_one n).le))))) :
    Q (DGHomotopyCategory.of R M) := by
  classical
  have hle (n : ℤ) (k : ℕ) : n - k ≤ n := by omega
  have hle' (n : ℤ) (k : ℕ) : n - (k + 1 : ℕ) ≤ n - k := by omega
  -- Each stage is the limit of its quotients by the earlier stages.
  have hstage (n : ℤ) : Q (DGHomotopyCategory.of R (ofSubmodule (F n) (hF n) (hd n))) := by
    refine prop_of_cofiltration Q hQ
      (X := fun k : ℕ ↦ ofSubmodule (F (n - k)) (hF _) (hd _))
      (s := fun k : ℕ ↦ ofSubmoduleInclusion (hF (n - (k + 1 : ℕ))) (hd _) (hF (n - k)) (hd _)
        (hmono (hle' n k)))
      (j := fun k : ℕ ↦ ofSubmoduleInclusion (hF (n - k)) (hd _) (hF n) (hd n) (hmono (hle n k)))
      (fun k ↦ ofSubmoduleInclusion_comp _ _ _ _ _ _ _ _) (fun p ↦ ?_) fun k ↦
        (prop_cone_iff_prop_cokernelObj Q hQ
          (closedHom_ofSubmoduleInclusion_injective _ _ _ _ _)).1
          (prop_cone_ofSubmoduleInclusion Q hF hd hmono hstep (hle n k))
    obtain ⟨m, hm⟩ := hbot p
    refine ⟨(n - m).toNat, fun x hx hxr ↦ (ofSubmoduleEquiv _ (hF n) (hd n)).injective <|
      Subtype.ext ?_⟩
    rw [mem_range_closedHom_ofSubmoduleInclusion_iff] at hxr
    rw [map_zero, ZeroMemClass.coe_zero]
    exact hm _ ((mem_ofSubmodule_grading_iff _ _ _).1 hx) (hmono (by omega) hxr)
  -- The module is the union of its stages.
  refine prop_of_sequentialColimit Q hQ (X := fun k : ℕ ↦ ofSubmodule (F k) (hF k) (hd k))
    (t := fun k : ℕ ↦ ofSubmoduleInclusion (hF k) (hd k) (hF (k + 1 : ℕ)) (hd (k + 1 : ℕ))
      (hmono (by omega)))
    (i := fun k : ℕ ↦ ofSubmoduleι (hF k) (hd k))
    (fun k ↦ ofSubmoduleInclusion_ofSubmoduleι _ _ _ _ _)
    (fun k ↦ closedHom_ofSubmoduleι_injective _ _) (fun x ↦ ?_) fun k ↦ hstage k
  choose n hn using htop
  obtain ⟨b, hb⟩ := ((decompose M.grading x).support.image n).bddAbove
  have hx : x ∈ F b.toNat := by
    rw [← sum_support_decompose M.grading x]
    exact sum_mem fun p hp ↦ hmono ((hb (Finset.mem_image_of_mem n hp)).trans (by omega))
      (hn p _ (SetLike.coe_mem _))
  exact ⟨b.toNat, (range_closedHom_ofSubmoduleι (hF _) (hd _)).ge hx⟩

end Filtration

end TauCeti.CurvedDGRightModuleCat
