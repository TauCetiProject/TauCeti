/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.ScalarQuotient
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.RingTheory.QuotSMulTop

/-!
# Cohomology of quotients by global functions

For a sheaf of modules `M` and a global function `f`, the cokernel `M/fM` and its reduction
maps are defined in `Modules.ScalarQuotient`. When multiplication by `f` on `M` is a
monomorphism, the coefficient sequence gives connecting maps
`Hⁱ(X, M/fM) → Hⁱ⁺¹(X, M)`.
Their kernels are the images of `Hⁱ(X, M)` and their images are exactly the classes killed by
`f`. A factorization `g = f * c` makes reduction `M/gM → M/fM` multiply the connecting class
by `c`. In particular, reduction from exponent `n` to exponent `m ≤ n` multiplies it by
`f ^ (n - m)`, rather than leaving it unchanged.

These equations identify the obstruction to lifting sections of the infinitesimal quotients
with a scalar-multiplication inverse system in first cohomology. This is the cohomological
input to comparison of sections with formal sections. No coherence, Noetherianity, or
acyclicity assumption is needed. If a power of `f` annihilates the `f`-power torsion in the
next cohomology group, every member of a compatible family of quotient classes lifts to a
class on `M`. If `Hⁱ(X, M)` is also `(f)`-adically complete, there is a unique class inducing
the whole family (`existsUnique_cohomologyMapLinear_eq_of_isAdicComplete`). For `i = 0`,
this is the formal-section comparison with completeness of the section module as input.

Multiplication by `f` is zero on every `Hⁱ(X, M/fM)`, with no hypothesis on `f`. For a scheme
over a ring `R` and `a ∈ R`, the cohomology of `M/aM` is therefore a module over `R ⧸ (a)`,
compatibly with its `R`-module structure; these are the coefficient rings of cohomology with
finite coefficients. On an affine scheme, for quasi-coherent `M`, reduction identifies
`H⁰(X, M/aM)` with `Γ(X, M)/aΓ(X, M)` (`cohomologyZeroScalarQuotientEquivOfIsAffine`): global
sections of quasi-coherent sheaves on an affine scheme are right exact.

## References

* The Stacks Project, Lemma 52.12.7, Tag 0EII (formal-section comparison).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Pointwise
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (f : Γ(X, ⊤))
variable [Mono (M.globalSectionsSmul f)]

/-- The connecting map for `0 → M → M → M/fM → 0`, linear over global functions. -/
def scalarδ (i : ℕ) :
    Cohomology (M.scalarQuotient f) i →ₗ[Γ(X, ⊤)] Cohomology M (i + 1) :=
  cohomologyδLinear (TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul f))
    i (i + 1) rfl

/-- The boundary is the connecting map of the coefficient short exact sequence. -/
lemma scalarδ_apply (i : ℕ) (x : Cohomology (M.scalarQuotient f) i) :
    M.scalarδ f i x =
      cohomologyδ (TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul f))
        i (i + 1) rfl x := by
  exact cohomologyδLinear_apply
    (TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul f)) i (i + 1) rfl x

/-- The kernel of reduction to `M/fM` on cohomology is the image of multiplication by `f`. -/
theorem exact_smul_cohomologyMapLinear (i : ℕ) :
    Function.Exact (f • LinearMap.id : Cohomology M i →ₗ[Γ(X, ⊤)] Cohomology M i)
      (cohomologyMapLinear (cokernel.π (M.globalSectionsSmul f)) i) := by
  have hs : ⇑(f • (LinearMap.id : Cohomology M i →ₗ[Γ(X, ⊤)] _)) =
      ⇑(cohomologyMap (M.globalSectionsSmul f) i) :=
    funext fun x ↦ (cohomologyMap_globalSectionsSmul_apply M i f x).symm
  rw [hs, coe_cohomologyMapLinear]
  exact exact_cohomologyMap_cohomologyMap
    (TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul f)) i

/-- A class on `M/fM` has zero boundary exactly when it lifts to a class on `M`. -/
theorem exact_cohomologyMapLinear_scalarδ (i : ℕ) :
    Function.Exact (cohomologyMapLinear (cokernel.π (M.globalSectionsSmul f)) i)
      (M.scalarδ f i) := by
  rw [coe_cohomologyMapLinear]
  have hδ := funext (M.scalarδ_apply f i)
  rw [hδ]
  exact exact_cohomologyMap_cohomologyδ
    (TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul f)) i (i + 1) rfl

/-- The image of the connecting map consists exactly of the classes annihilated by `f`. -/
theorem exact_scalarδ_smul (i : ℕ) :
    Function.Exact (M.scalarδ f i)
      (f • LinearMap.id : Cohomology M (i + 1) →ₗ[Γ(X, ⊤)] Cohomology M (i + 1)) := by
  have hδ := funext (M.scalarδ_apply f i)
  have hs : ⇑(f • (LinearMap.id : Cohomology M (i + 1) →ₗ[Γ(X, ⊤)] _)) =
      ⇑(cohomologyMap (M.globalSectionsSmul f) (i + 1)) :=
    funext fun x ↦ (cohomologyMap_globalSectionsSmul_apply M (i + 1) f x).symm
  rw [hδ, hs]
  exact exact_cohomologyδ_cohomologyMap
    (TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul f)) i (i + 1) rfl

variable {f} {g c : Γ(X, ⊤)} [Mono (M.globalSectionsSmul g)]

/-- Under reduction from `M/gM` to `M/fM` for `g = f * c`, the boundary is multiplied by `c`. -/
theorem scalarδ_scalarQuotientTransition (h : g = f * c) (i : ℕ)
    (x : Cohomology (M.scalarQuotient g) i) :
    M.scalarδ f i (cohomologyMapLinear (M.scalarQuotientTransition ⟨c, h⟩) i x) =
      c • M.scalarδ g i x := by
  rw [coe_cohomologyMapLinear, scalarδ_apply, scalarδ_apply]
  have hδ := cohomologyδ_naturality
    (TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul g))
    (TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul f))
    (M.scalarQuotientSequenceMap h) i (i + 1) rfl x
  simp only [scalarQuotientSequenceMap_τ₁, scalarQuotientSequenceMap_τ₃] at hδ
  exact hδ.symm.trans (cohomologyMap_globalSectionsSmul_apply M (i + 1) c _)

omit [Mono (M.globalSectionsSmul f)] in
/-- A class on `M/gM` lifts after reduction to `M/fM` if the factor `c` kills the
`g`-torsion in the next cohomology group. -/
theorem exists_cohomologyMapLinear_eq_of_smul_eq_zero (h : g = f * c)
    (i : ℕ) (x : Cohomology (M.scalarQuotient g) i)
    (hk : ∀ y : Cohomology M (i + 1), g • y = 0 → c • y = 0) :
    ∃ y : Cohomology M i,
      cohomologyMapLinear (cokernel.π (M.globalSectionsSmul f)) i y =
        cohomologyMapLinear (M.scalarQuotientTransition ⟨c, h⟩) i x := by
  have hw : M.globalSectionsSmul f ≫ M.globalSectionsSmul c = M.globalSectionsSmul g := by
    rw [← globalSectionsSmul_mul, mul_comm, ← h]
  have : Mono (M.globalSectionsSmul f) := mono_of_mono_fac hw
  apply (M.exact_cohomologyMapLinear_scalarδ f i _).mp
  rw [M.scalarδ_scalarQuotientTransition h i x]
  apply hk
  exact (M.exact_scalarδ_smul g i _).mpr ⟨x, rfl⟩

variable (f)

/-- Under reduction from exponent `n` to `m`, the boundary is multiplied by `f ^ (n - m)`. -/
theorem scalarδ_scalarPowerQuotientTransition {m n : ℕ} (h : m ≤ n) (i : ℕ)
    (x : Cohomology (M.scalarPowerQuotient f n) i) :
    M.scalarδ (f ^ m) i
        (cohomologyMapLinear (M.scalarPowerQuotientTransition f h) i x) =
      f ^ (n - m) • M.scalarδ (f ^ n) i x :=
  M.scalarδ_scalarQuotientTransition (by rw [← pow_add, Nat.add_sub_of_le h]) i x

/-- A class at level `n` lifts after reduction to level `m` if `f ^ (n - m)` kills the
`fⁿ`-torsion in the next cohomology group. -/
theorem exists_cohomologyMapLinear_eq_of_pow_smul_eq_zero {m n : ℕ} (h : m ≤ n)
    (i : ℕ) (x : Cohomology (M.scalarPowerQuotient f n) i)
    (hk : ∀ y : Cohomology M (i + 1), f ^ n • y = 0 → f ^ (n - m) • y = 0) :
    ∃ y : Cohomology M i,
      cohomologyMapLinear (cokernel.π (M.globalSectionsSmul (f ^ m))) i y =
        cohomologyMapLinear (M.scalarPowerQuotientTransition f h) i x :=
  M.exists_cohomologyMapLinear_eq_of_smul_eq_zero
    (by rw [← pow_add, Nat.add_sub_of_le h]) i x hk

/-- If a power of `f` annihilates the `f`-power torsion in the next cohomology group, every
class in a compatible quotient family lifts at each level. The lifts need not be compatible. -/
theorem exists_cohomologyMapLinear_eq_of_scalarPowerQuotientTransition_of_pow_smul_eq_zero
    (i : ℕ) (x : ∀ n, Cohomology (M.scalarPowerQuotient f n) i)
    (hx : ∀ n, cohomologyMapLinear (M.scalarPowerQuotientTransition f n.le_succ) i
      (x (n + 1)) = x n)
    {k : ℕ} (hk : ∀ m (y : Cohomology M (i + 1)), f ^ m • y = 0 → f ^ k • y = 0)
    (n : ℕ) :
    ∃ y : Cohomology M i,
      cohomologyMapLinear (cokernel.π (M.globalSectionsSmul (f ^ n))) i y = x n := by
  have hiter (m n : ℕ) (h : m ≤ n) :
      cohomologyMapLinear (M.scalarPowerQuotientTransition f h) i (x n) = x m := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      dsimp only [scalarPowerQuotientTransition]
      rw [← M.scalarQuotientTransition_comp (pow_dvd_pow f (Nat.le_succ n))
        (pow_dvd_pow f h), cohomologyMapLinear_comp, LinearMap.comp_apply, hx, ih]
  have hk' : ∀ y : Cohomology M (i + 1),
      f ^ (n + k) • y = 0 → f ^ (n + k - n) • y = 0 := by
    simpa only [Nat.add_sub_cancel_left] using hk (n + k)
  simpa only [hiter] using
    M.exists_cohomologyMapLinear_eq_of_pow_smul_eq_zero f (Nat.le_add_right n k) i
      (x (n + k)) hk'

/-- If `Hⁱ(X, M)` is `(f)`-adically complete and the `f`-power torsion in `Hⁱ⁺¹(X, M)`
is killed by a uniform power of `f`, every compatible family on `M/fⁿM` comes from a unique
class on `M`. For `i = 0` this compares sections with formal sections. -/
theorem existsUnique_cohomologyMapLinear_eq_of_isAdicComplete
    (i : ℕ) [IsAdicComplete (Ideal.span {f}) (Cohomology M i)]
    (x : ∀ n, Cohomology (M.scalarPowerQuotient f n) i)
    (hx : ∀ n, cohomologyMapLinear (M.scalarPowerQuotientTransition f n.le_succ) i
      (x (n + 1)) = x n)
    {k : ℕ} (hk : ∀ m (y : Cohomology M (i + 1)), f ^ m • y = 0 → f ^ k • y = 0) :
    ∃! y : Cohomology M i, ∀ n,
      cohomologyMapLinear (cokernel.π (M.globalSectionsSmul (f ^ n))) i y = x n := by
  classical
  let q (n : ℕ) := cohomologyMapLinear (cokernel.π (M.globalSectionsSmul (f ^ n))) i
  have hcongr (n : ℕ) (a b : Cohomology M i) :
      a ≡ b [SMOD ((Ideal.span {f}) ^ n • ⊤ : Submodule Γ(X, ⊤) (Cohomology M i))] ↔
        q n a = q n b := by
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simpa only [Submodule.mem_top, true_and, Set.mem_range, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, sub_eq_zero] using
        (M.exact_smul_cohomologyMapLinear (f ^ n) i (a - b)).symm
  choose z hz using
    M.exists_cohomologyMapLinear_eq_of_scalarPowerQuotientTransition_of_pow_smul_eq_zero
      f i x hx hk
  have hc : AdicCompletion.IsAdicCauchy (Ideal.span {f}) (Cohomology M i) z := by
    apply (AdicCompletion.isAdicCauchy_iff _ _ _).mpr
    intro n
    apply (hcongr n _ _).mpr
    have hred : cohomologyMapLinear (M.scalarPowerQuotientTransition f n.le_succ) i
        (q (n + 1) (z (n + 1))) = q n (z (n + 1)) := by
      dsimp only [q]
      rw [← LinearMap.comp_apply, ← cohomologyMapLinear_comp, π_comp_scalarQuotientTransition]
    rw [hz, hx] at hred
    exact (hz n).trans hred
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (inferInstance :
    IsPrecomplete (Ideal.span {f}) (Cohomology M i)) hc
  have hy' (n : ℕ) : q n y = x n := ((hcongr n _ _).mp (hy n)).symm.trans (hz n)
  refine ⟨y, hy', fun w hw ↦ ?_⟩
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {f})).mpr
  intro n
  exact (hcongr n _ _).mpr ((hw n).trans (hy' n).symm)

section Torsion

omit [Mono (M.globalSectionsSmul f)]

/-- Multiplication by `f` is zero on the cohomology of `M/fM`. -/
theorem smul_cohomology_scalarQuotient_self (i : ℕ) (x : Cohomology (M.scalarQuotient f) i) :
    f • x = 0 := by
  rw [← cohomologyMap_globalSectionsSmul_apply, ← coe_cohomologyMapLinear,
    globalSectionsSmul_scalarQuotient_self, cohomologyMapLinear_zero, LinearMap.zero_apply]

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] (a : R)

/-- For a scheme over `R` and `a ∈ R`, the cohomology of `M/aM` is killed by `a`. -/
theorem isTorsionBy_cohomology_scalarQuotient (i : ℕ) :
    Module.IsTorsionBy R (Cohomology (M.scalarQuotient (baseRingToGlobalSections R X a)) i) a :=
  fun x ↦ by rw [base_smul_cohomology, smul_cohomology_scalarQuotient_self]

/-- For a scheme over `R` and `a ∈ R`, the cohomology of `M/aM` is a module over `R ⧸ (a)`. -/
instance cohomologyScalarQuotientModule (i : ℕ) :
    Module (R ⧸ Ideal.span {a})
      (Cohomology (M.scalarQuotient (baseRingToGlobalSections R X a)) i) :=
  (isTorsionBy_cohomology_scalarQuotient M R a i).module

/-- A residue class acts on the cohomology of `M/aM` through any of its representatives. -/
lemma mk_smul_cohomology_scalarQuotient (i : ℕ) (r : R)
    (x : Cohomology (M.scalarQuotient (baseRingToGlobalSections R X a)) i) :
    Ideal.Quotient.mk (Ideal.span {a}) r • x = r • x :=
  Module.IsTorsionBy.mk_smul (isTorsionBy_cohomology_scalarQuotient M R a i) r x

/-- The actions of `R` and of `R ⧸ (a)` on the cohomology of `M/aM` are compatible. -/
instance isScalarTower_cohomology_scalarQuotient (i : ℕ) :
    IsScalarTower R (R ⧸ Ideal.span {a})
      (Cohomology (M.scalarQuotient (baseRingToGlobalSections R X a)) i) :=
  IsScalarTower.of_algebraMap_smul fun r x ↦ mk_smul_cohomology_scalarQuotient M R a i r x

end Torsion

section Affine

omit [Mono (M.globalSectionsSmul f)]

/-- The image of multiplication by a global function `r` on global sections is `rΓ(X, M)`. -/
private theorem range_sectionsFunctor_map_globalSectionsSmul (r : Γ(X, ⊤)) :
    LinearMap.range ((sectionsFunctor ⊤).map (M.globalSectionsSmul r)).hom =
      r • (⊤ : Submodule Γ(X, ⊤) Γ(M, ⊤)) := by
  refine Submodule.ext fun (s : Γ(M, ⊤)) ↦ ?_
  -- The left side is a submodule of `(sectionsFunctor ⊤).obj M`, so state membership in the right
  -- side with its module `Γ(M, ⊤)` fixed.
  have h : s ∈ r • (⊤ : Submodule Γ(X, ⊤) Γ(M, ⊤)) ↔ ∃ t ∈ (⊤ : Submodule _ _), r • t = s :=
    Submodule.mem_smul_pointwise_iff_exists _ _ _
  refine LinearMap.mem_range.trans (Iff.trans (exists_congr fun (t : Γ(M, ⊤)) ↦ ?_) h.symm)
  rw [sectionsFunctor_map_hom_apply, globalSectionsSmul_app_top_apply]
  exact (and_iff_right Submodule.mem_top).symm

variable [IsAffine X] [M.IsQuasicoherent]

/-- On an affine scheme, the global sections of `M/rM` are `Γ(X, M)/rΓ(X, M)`, linearly over the
global functions. -/
private def sectionsScalarQuotientEquiv (r : Γ(X, ⊤)) :
    Γ(M.scalarQuotient r, ⊤) ≃ₗ[Γ(X, ⊤)] QuotSMulTop r Γ(M, ⊤) :=
  sectionsCokernelEquiv (M.globalSectionsSmul r) (isAffineOpen_top X) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (range_sectionsFunctor_map_globalSectionsSmul M r)

private theorem sectionsScalarQuotientEquiv_π_app (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) :
    sectionsScalarQuotientEquiv M r ((cokernel.π (M.globalSectionsSmul r)).app ⊤ s) =
      Submodule.Quotient.mk s :=
  -- `sectionsCokernelEquiv` types sections as `(sectionsFunctor ⊤).obj M` rather than `Γ(M, ⊤)`,
  -- so we compose the two named lemmas instead of rewriting.
  (congrArg (Submodule.quotEquivOfEq _ _ (range_sectionsFunctor_map_globalSectionsSmul M r))
    (sectionsCokernelEquiv_π_app (M.globalSectionsSmul r) (isAffineOpen_top X) s)).trans
    (Submodule.quotEquivOfEq_mk _ _ _ _)

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] (a : R)

/-- **Degree-zero cohomology of `M/aM` on an affine scheme.** For a quasi-coherent sheaf `M` on an
affine scheme `X` over `R` and `a ∈ R`, reduction identifies `H⁰(X, M/aM)` with
`Γ(X, M)/aΓ(X, M)`, linearly over `R`. -/
def cohomologyZeroScalarQuotientEquivOfIsAffine :
    Cohomology (M.scalarQuotient (baseRingToGlobalSections R X a)) 0 ≃ₗ[R]
      QuotSMulTop a Γ(M, ⊤) :=
  letI : Algebra R Γ(X, ⊤) := (baseRingToGlobalSections R X).toAlgebra
  haveI (N : X.Modules) : IsScalarTower R Γ(X, ⊤) Γ(N, ⊤) :=
    .of_algebraMap_smul fun r s ↦ (base_smul_globalSections R X N r s).symm
  (cohomologyZeroBaseLinearEquiv R X _).trans
    (((sectionsScalarQuotientEquiv M (algebraMap R Γ(X, ⊤) a)).restrictScalars R).trans
      (QuotSMulTop.restrictScalarsEquiv a))

/-- Under `cohomologyZeroScalarQuotientEquivOfIsAffine`, the reduction of a class of `H⁰(X, M)` is
the residue class of the corresponding global section. -/
@[simp]
theorem cohomologyZeroScalarQuotientEquivOfIsAffine_cohomologyMap (x : Cohomology M 0) :
    cohomologyZeroScalarQuotientEquivOfIsAffine M R a
        (cohomologyMap (cokernel.π (M.globalSectionsSmul (baseRingToGlobalSections R X a))) 0 x) =
      Submodule.Quotient.mk (cohomologyZeroEquiv M x) := by
  let _ : Algebra R Γ(X, ⊤) := (baseRingToGlobalSections R X).toAlgebra
  have (N : X.Modules) : IsScalarTower R Γ(X, ⊤) Γ(N, ⊤) :=
    .of_algebraMap_smul fun r s ↦ (base_smul_globalSections R X N r s).symm
  rw [cohomologyZeroScalarQuotientEquivOfIsAffine, LinearEquiv.trans_apply,
    cohomologyZeroBaseLinearEquiv_apply, cohomologyZeroEquiv_cohomologyMap,
    LinearEquiv.trans_apply]
  exact (congrArg (QuotSMulTop.restrictScalarsEquiv a)
    (sectionsScalarQuotientEquiv_π_app M _ _)).trans (QuotSMulTop.restrictScalarsEquiv_mk a _)

/-- Under the inverse of `cohomologyZeroScalarQuotientEquivOfIsAffine`, the residue class of a
global section is the reduction of the corresponding class of `H⁰(X, M)`. -/
@[simp]
theorem cohomologyZeroScalarQuotientEquivOfIsAffine_symm_mk (s : Γ(M, ⊤)) :
    (cohomologyZeroScalarQuotientEquivOfIsAffine M R a).symm (Submodule.Quotient.mk s) =
      cohomologyMap (cokernel.π (M.globalSectionsSmul (baseRingToGlobalSections R X a))) 0
        ((cohomologyZeroEquiv M).symm s) := by
  rw [LinearEquiv.symm_apply_eq, cohomologyZeroScalarQuotientEquivOfIsAffine_cohomologyMap,
    AddEquiv.apply_symm_apply]

end Affine

end AlgebraicGeometry.Scheme.Modules
