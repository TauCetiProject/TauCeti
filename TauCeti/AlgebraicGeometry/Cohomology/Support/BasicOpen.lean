/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Localization
public import TauCeti.AlgebraicGeometry.Cohomology.Support
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Unit

/-!
# Cohomology with supports in `V(f)`

Let `M` be a quasi-coherent sheaf of modules on a quasi-compact quasi-separated scheme `X` and `f`
a global function. Take `Z = V(f)`, whose complement is the basic open `D(f)`. The restriction
`Hⁿ(X, M) → Hⁿ(D(f), M)` is the localization at the powers of `f`, so when `H^{n+1}(X, M) = 0`,
for instance when `X` is affine, the long exact sequence of supports
(`AlgebraicGeometry.Scheme.Modules.cohomologyWithSupportSuccLinearEquiv`) gives
`H^{n+1}_{V(f)}(X, M) ≅ Hⁿ(X, M)_f / Hⁿ(X, M)`, linearly over global functions
(`AlgebraicGeometry.Scheme.Modules.cohomologyWithSupportSuccComplBasicOpenLinearEquiv`). The same
holds with any localization of `Hⁿ(X, M)` at the powers of `f` in place of `Hⁿ(X, M)_f`
(`Scheme.Modules.cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule`).
For the structure sheaf on an affine scheme, in degree one, this is
`H¹_{V(f)}(X, 𝒪) ≅ Γ(X, 𝒪)_f / Γ(X, 𝒪)`
(`AlgebraicGeometry.Scheme.Modules.cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv`), and for
`X = Spec A` with any localization `B` of `A` away from `f` in place of `Γ(X, 𝒪)_f` it is `B / A`
(`AlgebraicGeometry.Scheme.Modules.cohomologyWithSupportOneComplBasicOpenSpecUnitAddEquiv`). For the
affine line `Spec R[t]` with `Z` the origin this is `R[t, t⁻¹] / R[t]`
(`TauCeti/Examples/AlgebraicGeometry/Cohomology/Support/DegreeOne.lean`), and for a discrete
valuation ring `R` with `f` a uniformizer it is `K / R` for the fraction field `K`
(`TauCeti/Examples/AlgebraicGeometry/Cohomology/Support/DVR.lean`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.cohomologyOnComplComplBasicOpenLinearEquiv`: on a
  quasi-compact quasi-separated scheme, for quasi-coherent `M`, `Hⁿ(D(f), M)` is any localization
  of `Hⁿ(X, M)` at the powers of `f`.
* `Scheme.Modules.cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule`:
  on a quasi-compact quasi-separated scheme with `H^{n+1}(X, M) = 0`,
  `H^{n+1}_{V(f)}(X, M) ≅ N / Hⁿ(X, M)` for a localization `Hⁿ(X, M) → N` at the powers of `f`,
  with the specialization `cohomologyWithSupportSuccComplBasicOpenLinearEquiv` (`N = Hⁿ(X, M)_f`).
* `AlgebraicGeometry.Scheme.Modules.exists_pow_smul_eq_zero_cohomologyWithSupport`: on any
  scheme, cohomology with supports in `Z ⊆ V(f)` of a quasi-coherent sheaf, on a quasi-compact
  quasi-separated open `W` with `W ∖ Z` quasi-compact, is `f`-power torsion. Its input is
  `AlgebraicGeometry.Scheme.Modules.exists_cohomologyOnResLinear_eq_pow_smul`: a power of `f`
  times a class on `W ∖ Z` is a restriction from `W`.
* `AlgebraicGeometry.Scheme.Modules.cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv`: on an
  affine scheme, `H¹_{V(f)}(X, 𝒪) ≅ Γ(X, 𝒪)_f / Γ(X, 𝒪)`.
* `AlgebraicGeometry.Scheme.Modules.cohomologyWithSupportOneComplBasicOpenSpecUnitAddEquiv`: for a
  localization `B` of a commutative ring `A` away from `f`, `H¹_{V(f)}(Spec A, 𝒪) ≅ B / A`.

## References

* [Stacks Project, Tag 0A39](https://stacks.math.columbia.edu/tag/0A39) (cohomology with
  supports)
-/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (f : Γ(X, ⊤))

/-- On a quasi-compact quasi-separated scheme, for a quasi-coherent `M` the restriction
`Hⁿ(X, M) → Hⁿ(D(f), M)`, with `D(f)` written as the complement of `V(f)`, is the localization at
the powers of `f`. -/
instance isLocalizedModule_cohomologyOnResLinear_complComplBasicOpen [CompactSpace X]
    [QuasiSeparatedSpace X] {M : X.Modules} [M.IsQuasicoherent] {n : ℕ} :
    IsLocalizedModule (.powers f) (cohomologyOnResLinear M n
      (inf_le_left : ⊤ ⊓ (X.basicOpen f).compl.compl ≤ ⊤)) :=
  isLocalizedModule_cohomologyOnResLinear_inf_basicOpen M f isCompact_univ isQuasiSeparated_univ
    _ (by rw [Opens.compl_compl]) n

section QuasiCompactQuasiSeparated

variable [CompactSpace X] [QuasiSeparatedSpace X] [M.IsQuasicoherent] {n : ℕ}

section IsLocalizedModule

variable {N : Type*} [AddCommGroup N] [Module Γ(X, ⊤) N] (g : cohomologyOn M n ⊤ →ₗ[Γ(X, ⊤)] N)
  [IsLocalizedModule (.powers f) g]

/-- On a quasi-compact quasi-separated scheme, for a quasi-coherent `M` and a localization
`g : Hⁿ(X, M) → N` at the powers of a global function `f`, the cohomology `Hⁿ(D(f), M)` of `M` on
the basic open `D(f)`, written as the complement of `V(f)`, is `N`, linearly over global
functions: both localize `Hⁿ(X, M)` at the powers of `f`. -/
noncomputable def cohomologyOnComplComplBasicOpenLinearEquiv :
    cohomologyOn M n (⊤ ⊓ (X.basicOpen f).compl.compl) ≃ₗ[Γ(X, ⊤)] N :=
  IsLocalizedModule.linearEquiv (.powers f) (cohomologyOnResLinear M n inf_le_left) g

/-- The identification of `Hⁿ(D(f), M)` with `N` sends the restriction of a global class `x` to
`g x`. -/
@[simp]
lemma cohomologyOnComplComplBasicOpenLinearEquiv_cohomologyOnRes (x : cohomologyOn M n ⊤) :
    M.cohomologyOnComplComplBasicOpenLinearEquiv f g
        (cohomologyOnRes M n (inf_le_left : ⊤ ⊓ (X.basicOpen f).compl.compl ≤ ⊤) x) =
      g x := by
  rw [← cohomologyOnResLinear_apply]
  exact IsLocalizedModule.linearEquiv_apply (.powers f) (cohomologyOnResLinear M n inf_le_left) g x

/-- The inverse of the identification of `Hⁿ(D(f), M)` with `N` sends `g x` to the restriction of
the global class `x`. -/
@[simp]
lemma cohomologyOnComplComplBasicOpenLinearEquiv_symm_apply (x : cohomologyOn M n ⊤) :
    (M.cohomologyOnComplComplBasicOpenLinearEquiv f g).symm (g x) =
      cohomologyOnRes M n (inf_le_left : ⊤ ⊓ (X.basicOpen f).compl.compl ≤ ⊤) x := by
  rw [← cohomologyOnResLinear_apply]
  exact IsLocalizedModule.linearEquiv_symm_apply (.powers f)
    (cohomologyOnResLinear M n inf_le_left) g x

/-- The identification of `Hⁿ(D(f), M)` with `N` carries the restrictions of global classes onto
the image of `g`. -/
theorem map_range_cohomologyOnComplComplBasicOpenLinearEquiv :
    (LinearMap.range (cohomologyOnResLinear M n
        (inf_le_left : ⊤ ⊓ (X.basicOpen f).compl.compl ≤ ⊤))).map
      (M.cohomologyOnComplComplBasicOpenLinearEquiv f g).toLinearMap = LinearMap.range g := by
  rw [← LinearMap.range_comp]
  refine congrArg LinearMap.range (LinearMap.ext fun x ↦ ?_)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cohomologyOnResLinear_apply,
    cohomologyOnComplComplBasicOpenLinearEquiv_cohomologyOnRes]

variable [Subsingleton (cohomologyOn M (n + 1) ⊤)]

/-- **Local cohomology along `V(f)`.** For a quasi-coherent `M` on a quasi-compact quasi-separated
scheme `X` with `H^{n+1}(X, M) = 0`, a global function `f` and any localization
`g : Hⁿ(X, M) → N` at the powers of `f`, `H^{n+1}_{V(f)}(X, M)` is the cokernel
`N / g(Hⁿ(X, M))`, linearly over global functions. -/
noncomputable def cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule :
    M.cohomologyWithSupport (X.basicOpen f).compl ⊤ (n + 1) ≃ₗ[Γ(X, ⊤)] N ⧸ LinearMap.range g :=
  (cohomologyWithSupportSuccLinearEquiv M (X.basicOpen f).compl ⊤ (add_comm 1 n)).symm.trans
    (Submodule.Quotient.equiv _ _ (M.cohomologyOnComplComplBasicOpenLinearEquiv f g)
      (M.map_range_cohomologyOnComplComplBasicOpenLinearEquiv f g))

/-- The identification of `H^{n+1}_{V(f)}(X, M)` with `N / g(Hⁿ(X, M))` sends the image under the
connecting map of a class on `D(f)` to the class of the corresponding element of `N`. -/
lemma cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule_cohomologyWithSupportδ
    (x : cohomologyOn M n (⊤ ⊓ (X.basicOpen f).compl.compl)) :
    M.cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule f g
        (M.cohomologyWithSupportδ (X.basicOpen f).compl ⊤ (add_comm 1 n) x) =
      Submodule.Quotient.mk (M.cohomologyOnComplComplBasicOpenLinearEquiv f g x) := by
  rw [cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule,
    LinearEquiv.trans_apply, cohomologyWithSupportSuccLinearEquiv_symm_cohomologyWithSupportδ,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]

/-- The identification of `H^{n+1}_{V(f)}(X, M)` with `N / g(Hⁿ(X, M))` sends the class of an
element of `N` back to the image under the connecting map of the corresponding class on `D(f)`. -/
@[simp]
lemma cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule_symm_mk (y : N) :
    (M.cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule f g).symm
        (Submodule.Quotient.mk y) =
      M.cohomologyWithSupportδ (X.basicOpen f).compl ⊤ (add_comm 1 n)
        ((M.cohomologyOnComplComplBasicOpenLinearEquiv f g).symm y) := by
  rw [LinearEquiv.symm_apply_eq,
    cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule_cohomologyWithSupportδ,
    LinearEquiv.apply_symm_apply]

end IsLocalizedModule

variable (n) [Subsingleton (cohomologyOn M (n + 1) ⊤)]

/-- **Local cohomology along `V(f)`.** For a quasi-coherent `M` on a quasi-compact quasi-separated
scheme `X` with `H^{n+1}(X, M) = 0` and a global function `f`, `H^{n+1}_{V(f)}(X, M)` is the
quotient `Hⁿ(X, M)_f / Hⁿ(X, M)` of the localization at the powers of `f` by the image of
`Hⁿ(X, M)`, linearly over global functions. -/
noncomputable def cohomologyWithSupportSuccComplBasicOpenLinearEquiv :
    M.cohomologyWithSupport (X.basicOpen f).compl ⊤ (n + 1) ≃ₗ[Γ(X, ⊤)]
      LocalizedModule (.powers f) (cohomologyOn M n ⊤) ⧸
        LinearMap.range (LocalizedModule.mkLinearMap (.powers f) (cohomologyOn M n ⊤)) :=
  M.cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule f _

/-- The identification of `H^{n+1}_{V(f)}(X, M)` with `Hⁿ(X, M)_f / Hⁿ(X, M)` sends the class of
an element of `Hⁿ(X, M)_f` back to the image under the connecting map of the corresponding class
on `D(f)`. -/
@[simp]
lemma cohomologyWithSupportSuccComplBasicOpenLinearEquiv_symm_mk
    (y : LocalizedModule (.powers f) (cohomologyOn M n ⊤)) :
    (M.cohomologyWithSupportSuccComplBasicOpenLinearEquiv f n).symm (Submodule.Quotient.mk y) =
      M.cohomologyWithSupportδ (X.basicOpen f).compl ⊤ (add_comm 1 n)
        ((M.cohomologyOnComplComplBasicOpenLinearEquiv f
          (LocalizedModule.mkLinearMap (.powers f) (cohomologyOn M n ⊤))).symm y) :=
  M.cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule_symm_mk f _ y

/-- The identification of `H^{n+1}_{V(f)}(X, M)` with `Hⁿ(X, M)_f / Hⁿ(X, M)` sends the image
under the connecting map of a class on `D(f)` to the class of the corresponding element of
`Hⁿ(X, M)_f`. -/
lemma cohomologyWithSupportSuccComplBasicOpenLinearEquiv_cohomologyWithSupportδ
    (x : cohomologyOn M n (⊤ ⊓ (X.basicOpen f).compl.compl)) :
    M.cohomologyWithSupportSuccComplBasicOpenLinearEquiv f n
        (M.cohomologyWithSupportδ (X.basicOpen f).compl ⊤ (add_comm 1 n) x) =
      Submodule.Quotient.mk (M.cohomologyOnComplComplBasicOpenLinearEquiv f
        (LocalizedModule.mkLinearMap (.powers f) (cohomologyOn M n ⊤)) x) :=
  M.cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule_cohomologyWithSupportδ f
    _ x

end QuasiCompactQuasiSeparated

section Torsion

variable {f} [M.IsQuasicoherent] {Z : Closeds X} {W : X.Opens}

/-- Let `M` be a quasi-coherent sheaf, `Z` a closed subset and `W` a quasi-compact quasi-separated
open with `W ∖ Z` quasi-compact. If the global function `f` vanishes on `Z`, that is
`D(f) ⊆ X ∖ Z`, then every class on `W ∖ Z`, multiplied by a suitable power of `f`, is the
restriction of a class on `W`. -/
theorem exists_cohomologyOnResLinear_eq_pow_smul (hW : IsCompact (W : Set X))
    (hW' : IsQuasiSeparated (W : Set X)) (hWZ : IsCompact ((W ⊓ Z.compl : X.Opens) : Set X))
    (hf : X.basicOpen f ≤ Z.compl) {q : ℕ} (z : cohomologyOn M q (W ⊓ Z.compl)) :
    ∃ (n : ℕ) (w : cohomologyOn M q W),
      cohomologyOnResLinear M q (inf_le_left : W ⊓ Z.compl ≤ W) w = f ^ n • z := by
  have hWf : W ⊓ X.basicOpen f ≤ W ⊓ Z.compl := inf_le_inf_left _ hf
  -- both restrictions to `W ⊓ D(f)` are localizations at the powers of `f`
  have := isLocalizedModule_cohomologyOnResLinear_inf_basicOpen M f hW hW'
    (inf_le_left : W ⊓ X.basicOpen f ≤ W) rfl q
  have := isLocalizedModule_cohomologyOnResLinear_inf_basicOpen M f hWZ
    (hW'.of_subset inf_le_left) hWf (by rw [inf_assoc, inf_eq_right.2 hf]) q
  -- on `W ⊓ D(f)`, some `f ^ m • z` is the restriction of a class `w` on `W`
  obtain ⟨⟨w, ⟨_, m, rfl⟩⟩, hw⟩ := IsLocalizedModule.surj (.powers f)
    (cohomologyOnResLinear M q (inf_le_left : W ⊓ X.basicOpen f ≤ W))
    (cohomologyOnResLinear M q hWf z)
  -- restricting from `W` to `W ⊓ D(f)` factors through `W ⊓ Zᶜ`
  have hres : cohomologyOnResLinear M q (inf_le_left : W ⊓ X.basicOpen f ≤ W) w =
      cohomologyOnResLinear M q hWf (cohomologyOnResLinear M q inf_le_left w) :=
    by simp only [cohomologyOnResLinear_apply, cohomologyOnRes_comp_apply]
  rw [_root_.Submonoid.smul_def, ← _root_.map_smul, hres] at hw
  -- so the two classes on `W ⊓ Zᶜ` agree after multiplication by a further power of `f`
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := IsLocalizedModule.exists_of_eq (S := .powers f) hw
  simp only [_root_.Submonoid.smul_def] at hl
  exact ⟨l + m, f ^ l • w, by rw [_root_.map_smul, ← hl, pow_add, mul_smul]⟩

/-- **Cohomology with supports is torsion.** Let `M` be a quasi-coherent sheaf on a scheme `X`,
`Z` a closed subset, and `W` a quasi-compact quasi-separated open with `W ∖ Z` quasi-compact. If
the global function `f` vanishes on `Z`, that is `D(f) ⊆ X ∖ Z`, then every class in
`H^q_Z(W, M)` is killed by a power of `f`. -/
theorem exists_pow_smul_eq_zero_cohomologyWithSupport (hW : IsCompact (W : Set X))
    (hW' : IsQuasiSeparated (W : Set X)) (hWZ : IsCompact ((W ⊓ Z.compl : X.Opens) : Set X))
    (hf : X.basicOpen f ≤ Z.compl) {q : ℕ} (x : M.cohomologyWithSupport Z W q) :
    ∃ n : ℕ, f ^ n • x = 0 := by
  have hWf : W ⊓ X.basicOpen f ≤ W ⊓ Z.compl := inf_le_inf_left _ hf
  -- the image of `x` in `H^q(W, M)` vanishes on `W ⊓ D(f) ⊆ W ∖ Z`, so a power of `f` kills it
  have hy : cohomologyOnResLinear M q (inf_le_left : W ⊓ X.basicOpen f ≤ W)
      (M.cohomologyWithSupportToCohomologyOn Z W q x) = 0 := by
    rw [cohomologyOnResLinear_apply, ← cohomologyOnRes_comp_apply M q hWf inf_le_left,
      ← cohomologyOnResLinear_apply M q (inf_le_left : W ⊓ Z.compl ≤ W),
      (exact_cohomologyWithSupportToCohomologyOn_cohomologyOnResLinear M Z W q).apply_apply_eq_zero,
      map_zero]
  have := isLocalizedModule_cohomologyOnResLinear_inf_basicOpen M f hW hW'
    (inf_le_left : W ⊓ X.basicOpen f ≤ W) rfl q
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (.powers f)
    (cohomologyOnResLinear M q (inf_le_left : W ⊓ X.basicOpen f ≤ W))).1 hy
  rw [_root_.Submonoid.smul_def, ← _root_.map_smul] at hk
  rcases q with _ | q₀
  · exact ⟨k, M.cohomologyWithSupportToCohomologyOn_zero_injective Z W
      (hk.trans (map_zero _).symm)⟩
  -- in positive degree, `f ^ k • x` is the boundary of a class `z` on `W ∖ Z`; some `f ^ n • z`
  -- is a restriction from `W`, so its boundary vanishes
  obtain ⟨z, hz⟩ := (exact_cohomologyWithSupportδ_cohomologyWithSupportToCohomologyOn M Z W
    (add_comm 1 q₀) _).1 hk
  obtain ⟨n, w, hw⟩ := M.exists_cohomologyOnResLinear_eq_pow_smul hW hW' hWZ hf z
  refine ⟨n + k, ?_⟩
  rw [pow_add, mul_smul, ← hz, ← _root_.map_smul, ← hw,
    (exact_cohomologyOnResLinear_cohomologyWithSupportδ M Z W
      (add_comm 1 q₀)).apply_apply_eq_zero]

end Torsion

/-- A localization `Γ(X, 𝒪) → A` of the global functions, composed with the identification of
`H⁰(⊤, 𝒪_X)` with the global sections of `𝒪_X`, is a localization of `H⁰(⊤, 𝒪_X)`. This is
`IsLocalizedModule.of_linearEquiv_right`; instance search cannot apply it directly because the
global sections of `𝒪_X` are the ring `Γ(X, 𝒪)` as a module over itself only after unfolding
beyond instance transparency. -/
instance isLocalizedModule_algebraLinearMap_comp_cohomologyOnZeroTopLinearEquiv_unit
    {S : Submonoid Γ(X, ⊤)} {A : Type*} [CommRing A] [Algebra Γ(X, ⊤) A] [IsLocalization S A] :
    IsLocalizedModule S (Algebra.linearMap Γ(X, ⊤) A ∘ₗ
      (cohomologyOnZeroTopLinearEquiv (Scheme.Modules.unit X)).toLinearMap) :=
  IsLocalizedModule.of_linearEquiv_right _ _ _

variable (X) [IsAffine X]

/-- **Local cohomology of the structure sheaf in degree one along `V(f)`.** For a global function
`f` on an affine scheme `X`, `H¹_{V(f)}(X, 𝒪_X)` is the quotient `Γ(X, 𝒪)_f / Γ(X, 𝒪)` of the
localization by the image of the global functions, linearly over global functions. -/
noncomputable def cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv :
    (Scheme.Modules.unit X).cohomologyWithSupport (X.basicOpen f).compl ⊤ 1 ≃ₗ[Γ(X, ⊤)]
      Localization.Away f ⧸ LinearMap.range (Algebra.linearMap Γ(X, ⊤) (Localization.Away f)) :=
  ((Scheme.Modules.unit X).cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule f
    (Algebra.linearMap Γ(X, ⊤) (Localization.Away f) ∘ₗ
      (cohomologyOnZeroTopLinearEquiv (Scheme.Modules.unit X)).toLinearMap)).trans
    (Submodule.quotEquivOfEq _ _ (LinearEquiv.range_comp _ _))

/-- The identification of `H¹_{V(f)}(X, 𝒪)` with `Γ(X, 𝒪)_f / Γ(X, 𝒪)` sends the image under the
connecting map of a class on `D(f)` to the class of the corresponding element of the
localization. -/
lemma cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv_cohomologyWithSupportδ
    (x : cohomologyOn (Scheme.Modules.unit X) 0 (⊤ ⊓ (X.basicOpen f).compl.compl)) :
    cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv X f
        ((Scheme.Modules.unit X).cohomologyWithSupportδ (X.basicOpen f).compl ⊤ (add_zero 1) x) =
      Submodule.Quotient.mk ((Scheme.Modules.unit X).cohomologyOnComplComplBasicOpenLinearEquiv f
        (Algebra.linearMap Γ(X, ⊤) (Localization.Away f) ∘ₗ
          (cohomologyOnZeroTopLinearEquiv (Scheme.Modules.unit X)).toLinearMap) x) := by
  rw [cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv, LinearEquiv.trans_apply,
    cohomologyWithSupportSuccComplBasicOpenLinearEquivOfIsLocalizedModule_cohomologyWithSupportδ,
    Submodule.quotEquivOfEq_mk]

/-- The identification of `H¹_{V(f)}(X, 𝒪)` with `Γ(X, 𝒪)_f / Γ(X, 𝒪)` sends the class of an
element of the localization back to the image under the connecting map of the corresponding class
on `D(f)`. -/
@[simp]
lemma cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv_symm_mk (y : Localization.Away f) :
    (cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv X f).symm (Submodule.Quotient.mk y) =
      (Scheme.Modules.unit X).cohomologyWithSupportδ (X.basicOpen f).compl ⊤ (add_zero 1)
        (((Scheme.Modules.unit X).cohomologyOnComplComplBasicOpenLinearEquiv f
          (Algebra.linearMap Γ(X, ⊤) (Localization.Away f) ∘ₗ
            (cohomologyOnZeroTopLinearEquiv (Scheme.Modules.unit X)).toLinearMap)).symm y) := by
  rw [LinearEquiv.symm_apply_eq,
    cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv_cohomologyWithSupportδ,
    LinearEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

variable {A : Type u} [CommRing A] (f : A) (B : Type*) [CommRing B] [Algebra A B]
  [IsLocalization.Away f B]

/-- The ring isomorphism `Γ(Spec A, 𝒪) ≅ A` sends the localization of the global functions at `f`
to any localization `B` of `A` away from `f`. -/
noncomputable def localizationAwayΓSpecRingEquiv :
    Localization.Away ((ΓSpecIso (.of A)).inv f) ≃+* B :=
  IsLocalization.ringEquivOfRingEquiv _ _ (ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
    (show (Submonoid.powers ((ΓSpecIso (.of A)).inv f)).map _ = Submonoid.powers f by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers ((ΓSpecIso (.of A)).inv_hom_id_apply f))

/-- `localizationAwayΓSpecRingEquiv` is compatible with the identification `Γ(Spec A, 𝒪) ≅ A`. -/
lemma localizationAwayΓSpecRingEquiv_algebraMap (a : Γ(Spec (.of A), ⊤)) :
    localizationAwayΓSpecRingEquiv f B (algebraMap _ _ a) =
      algebraMap A B ((ΓSpecIso (.of A)).hom a) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ a

/-- `localizationAwayΓSpecRingEquiv` carries the image of `Γ(Spec A, 𝒪)` onto the image of `A`. -/
lemma map_range_localizationAwayΓSpecRingEquiv :
    (LinearMap.range (Algebra.linearMap Γ(Spec (.of A), ⊤)
        (Localization.Away ((ΓSpecIso (.of A)).inv f)))).toAddSubgroup.map
        (localizationAwayΓSpecRingEquiv f B).toAddEquiv.toAddMonoidHom =
      (algebraMap A B).toAddMonoidHom.range := by
  ext y
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    Algebra.linearMap_apply, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨(ΓSpecIso (.of A)).hom a, (localizationAwayΓSpecRingEquiv_algebraMap f B a).symm⟩
  · rintro ⟨r, rfl⟩
    refine ⟨_, ⟨(ΓSpecIso (.of A)).inv r, rfl⟩, ?_⟩
    refine (localizationAwayΓSpecRingEquiv_algebraMap f B _).trans ?_
    exact congrArg _ ((ΓSpecIso (.of A)).inv_hom_id_apply r)

namespace Modules

/-- **Local cohomology of the structure sheaf of `Spec A` in degree one along `V(f)`.** For a
localization `B` of a commutative ring `A` away from `f`, `H¹_{V(f)}(Spec A, 𝒪)` is the quotient
`B / A` of `B` by the image of `A`. -/
noncomputable def cohomologyWithSupportOneComplBasicOpenSpecUnitAddEquiv :
    (unit (Spec (.of A))).cohomologyWithSupport
        ((Spec (.of A)).basicOpen ((ΓSpecIso (.of A)).inv f)).compl ⊤ 1 ≃+
      B ⧸ (algebraMap A B).toAddMonoidHom.range :=
  (cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv _ _).toAddEquiv.trans
    (QuotientAddGroup.congr _ _ (localizationAwayΓSpecRingEquiv f B).toAddEquiv
      (map_range_localizationAwayΓSpecRingEquiv f B))

/-- The identification of `H¹_{V(f)}(Spec A, 𝒪)` with `B / A` sends the class of an element of `B`
back through `localizationAwayΓSpecRingEquiv` to
`H¹_{V(f)}(Spec A, 𝒪) ≅ Γ(Spec A, 𝒪)_f / Γ(Spec A, 𝒪)`. -/
lemma cohomologyWithSupportOneComplBasicOpenSpecUnitAddEquiv_symm_mk (y : B) :
    (cohomologyWithSupportOneComplBasicOpenSpecUnitAddEquiv f B).symm (QuotientAddGroup.mk y) =
      (cohomologyWithSupportOneComplBasicOpenUnitLinearEquiv _ _).symm
        (Submodule.Quotient.mk ((localizationAwayΓSpecRingEquiv f B).symm y)) :=
  -- `rfl` rather than `rw [AddEquiv.symm_trans_apply, QuotientAddGroup.congr_symm,
  -- QuotientAddGroup.congr_mk]`: the definition composes an equivalence of `Submodule` quotients
  -- with one of `AddSubgroup` quotients, and the two quotient types (and `Submodule.Quotient.mk`
  -- and `QuotientAddGroup.mk`) agree only definitionally, so after unfolding the definition the
  -- goal is not type-correct at the transparency `rw` uses. Every step is an `rfl` lemma.
  (rfl)

end Modules

end AlgebraicGeometry.Scheme
