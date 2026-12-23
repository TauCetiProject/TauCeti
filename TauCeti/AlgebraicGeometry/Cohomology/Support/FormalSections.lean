/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens
public import TauCeti.AlgebraicGeometry.Cohomology.ScalarQuotient
public import TauCeti.AlgebraicGeometry.Cohomology.Support.LocalCohomology
public import TauCeti.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.AdicCompletion.BoundedQuotient

/-!
# Sections and formal sections on the complement of `V(I)`

Let `A` be a Noetherian ring, `I` an ideal, `M` an `A`-module and `U = Spec A ∖ V(I)`. The long
exact sequence of cohomology with supports in `V(I)`, with the vanishing of the higher cohomology
of `M~` on the affine `Spec A` and the identification of cohomology with supports with local
cohomology `H^q_I(M)`, relates the cohomology of `M~` on `U` to local cohomology: an element of
`A` that kills `H^{q+1}_I(M)` maps every class in `Hᵠ(U, M~)` to the restriction of a class on
`Spec A`. In degree zero, a power of `g` killing `H¹_I(M)` multiplies every section of `M~` over
`U` into the image of `M`; in degree `q ≥ 1`, an element killing `H^{q+1}_I(M)` kills
`Hᵠ(U, M~)`.

With this, the sections of `M~` over `U` are compared with the formal sections, the compatible
families of sections of the quotients `M~ / gⁿ M~` over `U` (Stacks, Lemma 52.12.7 (0EII)).
Assume that `A` is `g`-adically complete, `M` is finite, `g` is a nonzerodivisor on `M` and a
power of `g` kills `H¹_I(M)` and `H²_I(M)`. Then the sections of `M~` over `U` are `g`-adically
complete, since they contain the image of the finite module `M` with cokernel killed by a power
of `g` (`TauCeti.AlgebraicGeometry.isAdicComplete_tilde_sections_compl`), and a power of `g` kills
`H¹(U, M~)`. Together these give the comparison through
`AlgebraicGeometry.Scheme.Modules.existsUnique_cohomologyMapLinear_eq_of_isAdicComplete`: every
compatible family of sections of the quotients `M~ / gⁿ M~` on the open subscheme `U` comes from
a unique section of `M~` over `U`
(`TauCeti.AlgebraicGeometry.existsUnique_cohomologyMapLinear_eq_of_localCohomology`).

Stacks does not assume that `g` is a nonzerodivisor on `M`; in general the `g`-power torsion of
`M` has to be split off first, and that reduction is not carried out here.

## Main results

* `TauCeti.AlgebraicGeometry.smul_mem_range_cohomologyOnResLinear_of_localCohomology`: an element
  killing `H^{q+1}_I(M)` multiplies `Hᵠ(U, M~)` into the restrictions from `Spec A`.
* `TauCeti.AlgebraicGeometry.smul_cohomologyOn_compl_eq_zero_of_localCohomology`: an element
  killing `H^{q+2}_I(M)` kills `H^{q+1}(U, M~)`.
* `TauCeti.AlgebraicGeometry.isAdicComplete_tilde_sections_compl`: the sections of `M~` over `U`
  are `g`-adically complete.
* `TauCeti.AlgebraicGeometry.isAdicComplete_cohomology_zero_pullback_ι`: completeness of the
  sections of an `𝒪_{Spec A}`-module over `U` passes to the open subscheme `U`.
* `TauCeti.AlgebraicGeometry.existsUnique_cohomologyMapLinear_eq_of_localCohomology`: sections of
  `M~` over `U` are the formal sections, for `g` a nonzerodivisor on `M` (Stacks 0EII).

## References

* [The Stacks Project, Lemma 52.12.7](https://stacks.math.columbia.edu/tag/0EII)
* [The Stacks Project, Lemma 51.2.1](https://stacks.math.columbia.edu/tag/0A6T)
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

variable {A : CommRingCat.{u}} [IsNoetherianRing A] (I : Ideal A) {Z : Closeds (Spec A)}
  (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (M : ModuleCat.{u} A)

include hZ in
/-- **Annihilators of local cohomology move classes off `V(I)` into restrictions.** If `a ∈ A`
kills the local cohomology module `H^{q+1}_I(M)`, then multiplication by `a` sends every class of
`Hᵠ(U, M~)`, for `U` the complement of `V(I)`, to the restriction of a class on `Spec A`. -/
theorem smul_mem_range_cohomologyOnResLinear_of_localCohomology {q : ℕ} {a : A}
    (ha : ∀ x : (localCohomology I (q + 1)).obj M, a • x = 0)
    (y : cohomologyOn (tilde M) q (⊤ ⊓ Z.compl)) :
    (Scheme.ΓSpecIso A).inv a • y ∈ LinearMap.range
      (cohomologyOnResLinear (tilde M) q (inf_le_left : ⊤ ⊓ Z.compl ≤ ⊤)) := by
  refine LinearMap.mem_range.mpr
    ((exact_cohomologyOnResLinear_cohomologyWithSupportδ (tilde M) Z ⊤ (add_comm 1 q) _).mp ?_)
  rw [LinearMap.map_smul]
  apply (cohomologyWithSupportTildeAddEquiv I Z hZ M (q + 1)).injective
  rw [cohomologyWithSupportTildeAddEquiv_smul, ha, map_zero]

include hZ in
/-- **Higher cohomology off `V(I)` is killed with local cohomology.** If `a ∈ A` kills
`H^{q+2}_I(M)`, then `a` kills `H^{q+1}(U, M~)`, for `U` the complement of `V(I)`. -/
theorem smul_cohomologyOn_compl_eq_zero_of_localCohomology {q : ℕ} {a : A}
    (ha : ∀ x : (localCohomology I (q + 2)).obj M, a • x = 0)
    (y : cohomologyOn (tilde M) (q + 1) (⊤ ⊓ Z.compl)) :
    (Scheme.ΓSpecIso A).inv a • y = 0 := by
  obtain ⟨z, hz⟩ := smul_mem_range_cohomologyOnResLinear_of_localCohomology I hZ M ha y
  rw [← hz, Subsingleton.elim z 0, map_zero]

include hZ in
/-- **Sections off `V(I)` are complete.** Let `A` be a Noetherian `g`-adically complete ring and
`M` a finite `A`-module with `H¹_I(M)` killed by a power of `g`. Then the sections of `M~` over the
complement of `V(I)` form a `g`-adically complete `A`-module: they contain the image of `M` with
cokernel killed by a power of `g`. -/
theorem isAdicComplete_tilde_sections_compl [Module.Finite A M] {g : A}
    [IsAdicComplete (Ideal.span {g}) A] {k : ℕ}
    (hk : ∀ x : (localCohomology I 1).obj M, g ^ k • x = 0) :
    IsAdicComplete (Ideal.span {g}) Γ(tilde M, ⊤ ⊓ Z.compl) := by
  refine LinearMap.isAdicComplete_of_finite_of_pow_smul_top_le_range
    (tilde.toOpen M (⊤ ⊓ Z.compl)).hom (k := k) fun t ht ↦ ?_
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at ht
  obtain ⟨s, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht
  obtain ⟨z, hz⟩ := smul_mem_range_cohomologyOnResLinear_of_localCohomology I hZ M (q := 0) hk
    ((cohomologyOnZeroEquiv (tilde M) _).symm s)
  obtain ⟨m, hm⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤)).2
    (cohomologyOnZeroEquiv (tilde M) ⊤ z)
  refine ⟨m, ?_⟩
  have h := congrArg (cohomologyOnZeroEquiv (tilde M) _) hz
  rw [coe_cohomologyOnResLinear, cohomologyOnZeroEquiv_cohomologyOnRes,
    cohomologyOnZeroEquiv_smul, AddEquiv.apply_symm_apply, ← hm] at h
  rw [Scheme.Modules.smul_Spec_def]
  exact (congr($(tilde.toOpen_res M ⊤ _ (homOfLE inf_le_left)) m)).symm.trans h

omit [IsNoetherianRing A] in
/-- **Sections on an open subscheme are complete.** If the sections of an `𝒪_{Spec A}`-module `F`
over an open `U` are `g`-adically complete as an `A`-module, then the sections of `F|_U` on the open
subscheme `U` are adically complete for the restriction of `g` to `U`. -/
theorem isAdicComplete_cohomology_zero_pullback_ι {F : (Spec A).Modules} (U : (Spec A).Opens)
    {g : A} [IsAdicComplete (Ideal.span {g}) Γ(F, U)] :
    IsAdicComplete (Ideal.span {U.ι.appTop ((Scheme.ΓSpecIso A).inv g)})
      (Cohomology ((Scheme.Modules.pullback U.ι).obj F) 0) := by
  -- View the sections of `F|_U` as an `A`-module through `A ≅ Γ(Spec A, ⊤) ⟶ Γ(U, ⊤)`.
  let : Algebra A Γ(U.toScheme, ⊤) :=
    (U.ι.appTop.hom.comp (Scheme.ΓSpecIso A).inv.hom).toAlgebra
  have halg (a : A) :
      algebraMap A Γ(U.toScheme, ⊤) a = U.ι.appTop ((Scheme.ΓSpecIso A).inv a) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
  let : Module A (Cohomology ((Scheme.Modules.pullback U.ι).obj F) 0) :=
    Module.compHom _ (algebraMap A Γ(U.toScheme, ⊤))
  have : IsScalarTower A Γ(U.toScheme, ⊤)
      (Cohomology ((Scheme.Modules.pullback U.ι).obj F) 0) :=
    IsScalarTower.of_compHom _ _ _
  -- `Γ(F, U) ≅ H⁰(U, F) ≅ H⁰(U, F|_U)`, which is `A`-linear.
  let e : Γ(F, U) →ₗ[A] Cohomology ((Scheme.Modules.pullback U.ι).obj F) 0 :=
    { toFun s := cohomologyOnTopLinearEquiv _ 0
        (U.cohomologyOnPullbackι F 0 ((cohomologyOnZeroEquiv F U).symm s))
      map_add' _ _ := by simp only [map_add]
      map_smul' a s := by
        have h : (cohomologyOnZeroEquiv F U).symm (a • s) =
            (Scheme.ΓSpecIso A).inv a • (cohomologyOnZeroEquiv F U).symm s := by
          rw [AddEquiv.symm_apply_eq, cohomologyOnZeroEquiv_smul, AddEquiv.apply_symm_apply,
            Scheme.Modules.smul_Spec_def]
        rw [h, U.cohomologyOnPullbackι_smul, LinearEquiv.map_smul, RingHom.id_apply,
          ← algebraMap_smul Γ(U.toScheme, ⊤) a, halg] }
  have he : Function.Bijective e := (cohomologyOnTopLinearEquiv _ 0).bijective.comp
    ((U.cohomologyOnPullbackι_bijective F 0).comp (cohomologyOnZeroEquiv F U).symm.bijective)
  rw [← halg, IsAdicComplete.span_algebraMap_iff]
  exact .of_linearEquiv (LinearEquiv.ofBijective e he)

include hZ in
/-- **Formal sections off `V(I)`** (Stacks, Lemma 52.12.7 (0EII), for `g` a nonzerodivisor on
`M`). Let `A` be a Noetherian `g`-adically complete ring, `M` a finite `A`-module on which `g` is
a nonzerodivisor, and `k` such that `g ^ k` kills the local cohomology modules `H¹_I(M)` and
`H²_I(M)`. Let `U` be the complement of `V(I)` and `F = M~|_U` on the open subscheme `U`. Then
every compatible family of sections of the quotients `F / gⁿ F` comes from a unique section of
`F`: the sections of `M~` over `U` are the limit of the sections of `M~ / gⁿ M~` over `U`.
Unlike Stacks, `g` need not lie in `I`. -/
@[stacks 0EII "for `g` a nonzerodivisor on `M`"]
theorem existsUnique_cohomologyMapLinear_eq_of_localCohomology [Module.Finite A M] {g : A}
    [IsAdicComplete (Ideal.span {g}) A] (hg : IsSMulRegular M g) {k : ℕ}
    (h₁ : ∀ x : (localCohomology I 1).obj M, g ^ k • x = 0)
    (h₂ : ∀ x : (localCohomology I 2).obj M, g ^ k • x = 0) (U : (Spec A).Opens)
    (hU : U = ⊤ ⊓ Z.compl)
    (x : ∀ n, Cohomology (((Scheme.Modules.pullback U.ι).obj (tilde M)).scalarPowerQuotient
      (U.ι.appTop ((Scheme.ΓSpecIso A).inv g)) n) 0)
    (hx : ∀ n, cohomologyMapLinear (((Scheme.Modules.pullback U.ι).obj
      (tilde M)).scalarPowerQuotientTransition (U.ι.appTop ((Scheme.ΓSpecIso A).inv g))
        n.le_succ) 0 (x (n + 1)) = x n) :
    ∃! y : Cohomology ((Scheme.Modules.pullback U.ι).obj (tilde M)) 0, ∀ n,
      cohomologyMapLinear (cokernel.π (((Scheme.Modules.pullback U.ι).obj
        (tilde M)).globalSectionsSmul (U.ι.appTop ((Scheme.ΓSpecIso A).inv g) ^ n))) 0 y =
        x n := by
  -- The local cohomology hypotheses, read on `U`.
  have hcomplete : IsAdicComplete (Ideal.span {g}) Γ(tilde M, U) := by
    rw [hU]
    exact isAdicComplete_tilde_sections_compl I hZ M h₁
  have hkill : ∀ y : cohomologyOn (tilde M) 1 U, (Scheme.ΓSpecIso A).inv (g ^ k) • y = 0 := by
    rw [hU]
    exact smul_cohomologyOn_compl_eq_zero_of_localCohomology I hZ M (q := 0) h₂
  -- `e n` identifies `Hⁿ(U, M~)` with the cohomology of `M~|_U` on the open subscheme `U`.
  let e (n : ℕ) : cohomologyOn (tilde M) n U →
      Cohomology ((Scheme.Modules.pullback U.ι).obj (tilde M)) n :=
    fun z ↦ cohomologyOnTopLinearEquiv _ n (U.cohomologyOnPullbackι (tilde M) n z)
  have he (n : ℕ) : Function.Bijective (e n) :=
    (cohomologyOnTopLinearEquiv _ n).bijective.comp (U.cohomologyOnPullbackι_bijective _ n)
  have hsmul (n : ℕ) (r : Γ(Spec A, ⊤)) (z : cohomologyOn (tilde M) n U) :
      e n (r • z) = U.ι.appTop r • e n z := by
    dsimp only [e]
    rw [U.cohomologyOnPullbackι_smul, LinearEquiv.map_smul]
  -- Multiplication by `g` on `M~|_U` is a monomorphism.
  have : Mono (((Scheme.Modules.pullback U.ι).obj (tilde M)).globalSectionsSmul
      (U.ι.appTop ((Scheme.ΓSpecIso A).inv g))) := by
    have : Mono (g • 𝟙 M) := (ModuleCat.mono_iff_injective _).2 hg
    rw [← pullback_map_globalSectionsSmul, ← tilde_map_smul_id]
    infer_instance
  -- The sections of `M~|_U` are `g`-adically complete.
  have := isAdicComplete_cohomology_zero_pullback_ι U (F := tilde M) (g := g)
  refine existsUnique_cohomologyMapLinear_eq_of_isAdicComplete _ _ 0 x hx (k := k) ?_
  -- A power of `g` kills `H¹(U, M~|_U)`.
  intro m y _
  obtain ⟨z, rfl⟩ := (he 1).2 y
  rw [← map_pow, ← hsmul, ← map_pow, hkill z]
  simp [e]

end TauCeti.AlgebraicGeometry
