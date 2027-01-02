/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1.CommRing
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.Algebra.Module.Projective.Schanuel
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Module.Torsion.Ideal.Finite
import TauCeti.CategoryTheory.GrothendieckGroup.Resolving
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Unipotent automorphisms vanish in `K₁` of a regular ring

Let `R` be a commutative Noetherian ring over which every finitely generated module has finite
projective dimension. Then a unipotent automorphism of a finitely generated projective module has
trivial class in `K₁(R)`.

The proof applies Weibel's resolution theorem to the exact category of finitely generated modules
with a nilpotent endomorphism, that is, of finitely generated `R[X]`-modules on which `X` acts
nilpotently. The modules which are projective over `R` form a resolving subcategory: the free
`R[X] ⧸ (X ^ m)`-modules cover every object. The class of `1 + N` in `K₁(R)` is additive on the
subcategory, so it extends to the whole category, where the filtration by the images of the powers
of `N` shows that a module with its nilpotent endomorphism `N` and the same module with the zero
endomorphism have the same class.

## Main results

* `TauCeti.AlgebraicK1.ofLinearEquiv_eq_one_of_isNilpotent_sub_one`: a unipotent automorphism of a
  finitely generated projective module has trivial class.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, §3, and
  Chapter II, Theorem 7.6.
* H. Bass, A. Heller, R. G. Swan, *The Whitehead group of a polynomial extension*, Publ. Math.
  IHÉS 22 (1964).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial
open scoped ModuleCat.RestrictedAction

namespace TauCeti.AlgebraicK1

universe u

variable (R : Type u) [CommRing R]

/-- The `R`-module underlying an `R[X]`-module. -/
private abbrev res (M : ModuleCat.{u} R[X]) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (algebraMap R R[X])).obj M

/-- The `R`-linear map underlying an `R[X]`-linear map. -/
private abbrev resMap {M N : ModuleCat.{u} R[X]} (f : M ⟶ N) : res R M →ₗ[R] res R N :=
  ((ModuleCat.restrictScalars (algebraMap R R[X])).map f).hom

-- Restriction of scalars keeps the carrier and the underlying function.
private theorem resMap_apply {M N : ModuleCat.{u} R[X]} (f : M ⟶ N) (x : res R M) :
    resMap R f x = f.hom x :=
  ModuleCat.restrictScalars.map_apply (algebraMap R R[X]) f x

private theorem resMap_X_smul {M N : ModuleCat.{u} R[X]} (f : M ⟶ N) (x : res R M) :
    resMap R f ((X : R[X]) • x) = (X : R[X]) • resMap R f x := by
  rw [resMap_apply, resMap_apply]
  -- The polynomial action on the unchanged carrier is the original action on M and N.
  exact f.hom.map_smul X x

/-- Finitely generated `R[X]`-modules on which `X` acts nilpotently. -/
private def nilModules : ObjectProperty (ModuleCat.{u} R[X]) := fun M =>
  Module.Finite R[X] M ∧ ∃ m : ℕ, ∀ x : M, (X : R[X]) ^ m • x = 0

private theorem isExtensionClosed_nilModules :
    (ExactStructure.abelian (ModuleCat.{u} R[X])).IsExtensionClosed (nilModules R) where
  prop_X₂ {S} hS h₁ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS
    obtain ⟨_, m, hm⟩ := h₁
    obtain ⟨_, n, hn⟩ := h₃
    have hfg := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    refine ⟨Module.Finite.of_exact hfg hS.moduleCat_surjective_g, m + n, fun x => ?_⟩
    obtain ⟨y, hy⟩ := (hfg _).mp
      (show S.g.hom ((X : R[X]) ^ n • x) = 0 by rw [map_smul, hn])
    rw [pow_add, mul_smul, ← hy, ← map_smul, hm, map_zero]

private instance : (nilModules R).ContainsZero :=
  ⟨⟨ModuleCat.of R[X] PUnit, ModuleCat.isZero_of_subsingleton _, inferInstance, 0,
    fun _ => Subsingleton.elim (α := PUnit) _ _⟩⟩

private instance : (nilModules R).IsClosedUnderIsomorphisms :=
  (isExtensionClosed_nilModules R).isClosedUnderIsomorphisms

private instance : (nilModules R).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_nilModules R).isClosedUnderBinaryProducts

private instance : ObjectProperty.EssentiallySmall.{u} (nilModules R) :=
  ObjectProperty.EssentiallySmall.of_le (Q := ModuleCat.isFG R[X])
    fun M h => (ModuleCat.isFG_iff M).mpr h.1

private instance : EssentiallySmall.{u} (nilModules R).FullSubcategory := inferInstance

/-- The exact structure of the finitely generated modules with a nilpotent endomorphism. -/
private abbrev nilStructure : ExactStructure (nilModules R).FullSubcategory :=
  (ExactStructure.abelian (ModuleCat.{u} R[X])).fullSubcategory (nilModules R)
    (isExtensionClosed_nilModules R)

private theorem nilStructure_conflation_iff (S : ShortComplex (nilModules R).FullSubcategory) :
    (nilStructure R).Conflation S ↔ (S.map (nilModules R).ι).ShortExact :=
  (ExactStructure.fullSubcategory_conflation_iff
    (E := ExactStructure.abelian (ModuleCat.{u} R[X])) (isExtensionClosed_nilModules R) S).trans
    (ExactStructure.abelian_conflation _)

private theorem exact_of_conflation {S : ShortComplex (nilModules R).FullSubcategory}
    (hS : (nilStructure R).Conflation S) :
    Function.Injective (resMap R S.f.hom) ∧ Function.Surjective (resMap R S.g.hom) ∧
      Function.Exact (resMap R S.f.hom) (resMap R S.g.hom) := by
  rw [nilStructure_conflation_iff] at hS
  -- The carriers and the functions in this exact sequence are unchanged by restriction.
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact
  refine ⟨fun x y h => hS.moduleCat_injective_f ?_, fun z => ?_, fun y => ?_⟩
  · rwa [resMap_apply, resMap_apply] at h
  · obtain ⟨y, hy⟩ := hS.moduleCat_surjective_g z
    exact ⟨y, (resMap_apply R _ y).trans hy⟩
  · simp only [resMap_apply, Set.mem_range]
    exact he y

private instance (M : (nilModules R).FullSubcategory) : Module.Finite R (res R M.obj) := by
  obtain ⟨_, m, hm⟩ := M.property
  obtain ⟨k, f, hf⟩ := ((Module.isTorsionBySet_span_singleton_iff _).mpr hm).exists_surjective_pi
  have := Polynomial.Monic.finite_quotient (monic_X_pow (R := R) m)
  -- Restriction of scalars keeps the carrier, so the same surjection lands in `res R M.obj`.
  exact Module.Finite.of_surjective
    ((show _ →ₗ[R[X]] res R M.obj from f).restrictScalars R) hf

/-- The modules with a nilpotent endomorphism which are projective over `R`. -/
private def projectiveModules : ObjectProperty (nilModules R).FullSubcategory := fun M =>
  Module.Projective R (res R M.obj)

private theorem projectiveModules_iff {M : (nilModules R).FullSubcategory} :
    projectiveModules R M ↔ Module.Projective R (res R M.obj) :=
  Iff.rfl

private instance (M : (projectiveModules R).FullSubcategory) :
    Module.Projective R (res R M.obj.obj) :=
  (projectiveModules_iff R).mp M.property

private instance : ObjectProperty.EssentiallySmall.{u} (projectiveModules R) :=
  ObjectProperty.EssentiallySmall.of_le (Q := ⊤) le_top

private instance : EssentiallySmall.{u} (projectiveModules R).FullSubcategory := inferInstance

private theorem isExtensionClosed_projectiveModules :
    (nilStructure R).IsExtensionClosed (projectiveModules R) where
  prop_X₂ {S} hS h₁ h₃ := by
    obtain ⟨hf, hg, hfg⟩ := exact_of_conflation R hS
    have := (projectiveModules_iff R).mp h₁
    have := (projectiveModules_iff R).mp h₃
    exact (projectiveModules_iff R).mpr (Module.Projective.of_exact hf hg hfg)

private instance : (projectiveModules R).ContainsZero := by
  refine ⟨⟨⟨ModuleCat.of R[X] PUnit, inferInstance, 0,
    fun _ => Subsingleton.elim (α := PUnit) _ _⟩, ?_, ?_⟩⟩
  · exact IsZero.of_full_of_faithful_of_isZero (nilModules R).ι _
      (@ModuleCat.isZero_of_subsingleton R[X] _ (ModuleCat.of R[X] PUnit.{u + 1})
        (inferInstanceAs (Subsingleton PUnit.{u + 1})))
  · -- Restriction of scalars keeps the carrier `PUnit`.
    have : Subsingleton (res R (ModuleCat.of R[X] PUnit.{u + 1})) :=
      inferInstanceAs (Subsingleton PUnit.{u + 1})
    exact (projectiveModules_iff R).mpr inferInstance

private instance : (projectiveModules R).IsClosedUnderIsomorphisms :=
  (isExtensionClosed_projectiveModules R).isClosedUnderIsomorphisms

private instance : (projectiveModules R).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_projectiveModules R).isClosedUnderBinaryProducts

private theorem prop_X₁_of_conflation {S : ShortComplex (nilModules R).FullSubcategory}
    (hS : (nilStructure R).Conflation S) (h₂ : projectiveModules R S.X₂)
    (h₃ : projectiveModules R S.X₃) : projectiveModules R S.X₁ := by
  obtain ⟨hf, hg, hfg⟩ := exact_of_conflation R hS
  have := (projectiveModules_iff R).mp h₂
  have := (projectiveModules_iff R).mp h₃
  have := (resMap R S.g.hom).projective_ker_of_surjective hg
  exact (projectiveModules_iff R).mpr
    (Module.Projective.of_equiv (hfg.linearEquivOfInjective hf).symm)

/-- One step of a resolution: every module with a nilpotent endomorphism is a quotient of a
module free over `R`, and the projective dimension of the kernel is smaller by one. -/
private theorem exists_conflation_projectiveModules [IsNoetherianRing R]
    (M : (nilModules R).FullSubcategory) :
    ∃ (K F : (nilModules R).FullSubcategory) (i : K ⟶ F) (p : F ⟶ M) (zero : i ≫ p = 0),
      projectiveModules R F ∧ (nilStructure R).Conflation (ShortComplex.mk i p zero) ∧
        ∀ n, HasProjectiveDimensionLE (res R M.obj) (n + 1) →
          HasProjectiveDimensionLE (res R K.obj) n := by
  obtain ⟨_, m, hm⟩ := M.property
  obtain ⟨k, f, hf⟩ := ((Module.isTorsionBySet_span_singleton_iff _).mpr hm).exists_surjective_pi
  have := Polynomial.Monic.finite_quotient (monic_X_pow (R := R) m)
  have := Polynomial.Monic.free_quotient (monic_X_pow (R := R) m)
  have hX (x : Fin k → R[X] ⧸ Ideal.span {(X : R[X]) ^ m}) : (X : R[X]) ^ m • x = 0 := by
    refine funext fun i => ?_
    obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (x i)
    rw [Pi.smul_apply, Pi.zero_apply, ← hp, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let F : (nilModules R).FullSubcategory :=
    ⟨ModuleCat.of R[X] (Fin k → R[X] ⧸ Ideal.span {(X : R[X]) ^ m}),
      Module.Finite.of_restrictScalars_finite R _ _, m, hX⟩
  let K : (nilModules R).FullSubcategory :=
    ⟨ModuleCat.of R[X] (LinearMap.ker f),
      inferInstanceAs (Module.Finite R[X] (LinearMap.ker f)), m,
      fun x => Subtype.ext (hX x.val)⟩
  let i : K ⟶ F := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.ker f).subtype)
  let p : F ⟶ M := ObjectProperty.homMk (ModuleCat.ofHom f)
  have zero : i ≫ p = 0 := ObjectProperty.hom_ext _
    (ModuleCat.hom_ext (LinearMap.ext fun x => x.property))
  -- `LinearMap.shortComplexKer f` is by definition the short complex of the inclusion of
  -- `LinearMap.ker f` and `f`.
  have hconf : (nilStructure R).Conflation (ShortComplex.mk i p zero) :=
    ExactStructure.fullSubcategory_conflation_homMk
      ((ExactStructure.abelian_conflation _).2 (LinearMap.shortExact_shortComplexKer hf))
  have hF : projectiveModules R F := (projectiveModules_iff R).mpr <| Module.Projective.of_equiv
    (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := R[X])
      (Fin k → R[X] ⧸ Ideal.span {(X : R[X]) ^ m})).symm.toLinearEquiv
  refine ⟨K, F, i, p, zero, hF, hconf, fun n hn => ?_⟩
  -- The terms `S.X₁`, `S.X₂` and `S.X₃` of the mapped short complex are, by definition, the
  -- restrictions `res R K.obj`, `res R F.obj` and `res R M.obj`.
  let S := ((ShortComplex.mk i p zero).map (nilModules R).ι).map
    (ModuleCat.restrictScalars (algebraMap R R[X]))
  have hS : S.ShortExact := ((nilStructure_conflation_iff R _).mp hconf).map_of_exact _
  have : Projective S.X₂ :=
    (IsProjective.iff_projective (R := R) (res R F.obj)).mp ((projectiveModules_iff R).mp hF)
  exact (hS.hasProjectiveDimensionLT_X₃_iff n this).mp hn

/-- Every finitely generated module with a nilpotent endomorphism has a finite resolution by
modules which are projective over `R`. -/
private theorem admitsFiniteResolution_projectiveModules [IsNoetherianRing R]
    (hR : ∀ M : ModuleCat.{u} R, Module.Finite R M → ∃ n, HasProjectiveDimensionLE M n)
    (M : (nilModules R).FullSubcategory) :
    (nilStructure R).admitsFiniteResolution (projectiveModules R) M := by
  obtain ⟨n, hn⟩ := hR (res R M.obj) inferInstance
  refine (ExactStructure.admitsFiniteResolution_iff _ _).mpr ?_
  induction n generalizing M with
  | zero =>
    have : Projective (res R M.obj) := projective_iff_hasProjectiveDimensionLT_one.mpr hn
    exact ⟨.base ((projectiveModules_iff R).mpr
      ((IsProjective.iff_projective (R := R) (res R M.obj)).mpr this))⟩
  | succ n ih =>
    obtain ⟨K, F, i, p, zero, hF, hconf, hK⟩ := exists_conflation_projectiveModules R M
    exact ⟨.step hF i p zero hconf (ih K (hK n hn)).some⟩

private theorem isResolving_projectiveModules [IsNoetherianRing R]
    (hR : ∀ M : ModuleCat.{u} R, Module.Finite R M → ∃ n, HasProjectiveDimensionLE M n) :
    (nilStructure R).IsResolving (projectiveModules R) where
  isExtensionClosed := isExtensionClosed_projectiveModules R
  prop_X₁ hS h₂ h₃ := prop_X₁_of_conflation R hS h₂ h₃
  finiteResolution := admitsFiniteResolution_projectiveModules R hR

/-- A finitely generated module with a nilpotent endomorphism as an `R[X]`-module. -/
private abbrev ofEnd (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V]
    (N : Module.End R V) (hN : IsNilpotent N) : (nilModules R).FullSubcategory :=
  ⟨ModuleCat.of R[X] (Module.AEval' N), inferInstanceAs (Module.Finite R[X] (Module.AEval' N)), by
    obtain ⟨m, hm⟩ := hN
    refine ⟨m, fun x => ?_⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of N).surjective x
    -- Evaluate the nilpotence condition on the underlying polynomial module.
    change (X ^ m : R[X]) • Module.AEval'.of N v = 0
    rw [Module.AEval.X_pow_smul_of, hm, zero_smul, map_zero]⟩

/-- A short exact sequence of modules with nilpotent endomorphisms gives a relation in `K₀`. -/
private theorem of_ofEnd_eq_add {V₁ V₂ V₃ : Type u} [AddCommGroup V₁] [Module R V₁]
    [Module.Finite R V₁] [AddCommGroup V₂] [Module R V₂] [Module.Finite R V₂] [AddCommGroup V₃]
    [Module R V₃] [Module.Finite R V₃] {N₁ : Module.End R V₁} {N₂ : Module.End R V₂}
    {N₃ : Module.End R V₃} (h₁ : IsNilpotent N₁) (h₂ : IsNilpotent N₂) (h₃ : IsNilpotent N₃)
    {f : V₁ →ₗ[R] V₂} {g : V₂ →ₗ[R] V₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfN : ∀ v, f (N₁ v) = N₂ (f v)) (hgN : ∀ v, g (N₂ v) = N₃ (g v)) :
    (ExactK0.of (ofEnd R V₂ N₂ h₂) : ExactK0.{u} (nilStructure R)) =
      ExactK0.of (ofEnd R V₁ N₁ h₁) + ExactK0.of (ofEnd R V₃ N₃ h₃) := by
  let i : ofEnd R V₁ N₁ h₁ ⟶ ofEnd R V₂ N₂ h₂ :=
    ObjectProperty.homMk (ModuleCat.ofHom (Module.AEval'.map f hfN))
  let p : ofEnd R V₂ N₂ h₂ ⟶ ofEnd R V₃ N₃ h₃ :=
    ObjectProperty.homMk (ModuleCat.ofHom (Module.AEval'.map g hgN))
  have hex := Module.AEval'.map_exact hfN hgN hfg
  have zero : i ≫ p = 0 := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x =>
    hex.apply_apply_eq_zero x))
  exact ExactK0.of_eq_add_of_conflation zero (ExactStructure.fullSubcategory_conflation_homMk
    (w := ModuleCat.hom_ext (LinearMap.ext hex.apply_apply_eq_zero))
    ((ExactStructure.abelian_conflation _).2 (ModuleCat.shortComplex_shortExact _ hex
      (Module.AEval'.map_injective hfN hf) (Module.AEval'.map_surjective hgN hg))))

/-- In `K₀` a module with a nilpotent endomorphism has the class of the same module with the zero
endomorphism. -/
private theorem of_ofEnd_eq_of_zero {V : Type u} [AddCommGroup V] [Module R V] [Module.Finite R V]
    {N : Module.End R V} (hN : IsNilpotent N) :
    (ExactK0.of (ofEnd R V N hN) : ExactK0.{u} (nilStructure R)) =
      ExactK0.of (ofEnd R V 0 .zero) := by
  obtain ⟨m, hm⟩ := id hN
  induction m generalizing V with
  | zero =>
    have : Subsingleton V := ⟨fun x y => by
      have h (v : V) : v = 0 := by
        simpa only [pow_zero, one_apply_eq_self, LinearMap.zero_apply] using
          LinearMap.congr_fun hm v
      rw [h x, h y]⟩
    obtain rfl : N = 0 := Subsingleton.elim _ _
    rfl
  | succ m ih =>
    let W := LinearMap.range N
    have hW : ∀ v ∈ W, N v ∈ W := fun v _ => LinearMap.mem_range_self N v
    let NW : Module.End R W := N.restrict hW
    have hm' : NW ^ m = 0 := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      rw [Module.End.pow_restrict m hW]
      rw [LinearMap.coe_restrict_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]
      obtain ⟨v, hv⟩ := x.property
      rw [← hv, ← mul_apply_eq_comp, ← pow_succ, hm, LinearMap.zero_apply]
    have hNW : IsNilpotent NW := ⟨m, hm'⟩
    have h₁ := of_ofEnd_eq_add R (N₃ := (0 : Module.End R (V ⧸ W))) hNW hN .zero
      W.injective_subtype W.mkQ_surjective (LinearMap.exact_subtype_mkQ W) (fun _ => rfl)
      (fun v => by
        rw [Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self N v)
    have h₂ := of_ofEnd_eq_add R (N₁ := (0 : Module.End R W)) (N₂ := (0 : Module.End R V))
      (N₃ := (0 : Module.End R (V ⧸ W))) .zero .zero .zero W.injective_subtype W.mkQ_surjective
      (LinearMap.exact_subtype_mkQ W) (fun _ => rfl) (fun _ => map_zero _)
    rw [h₁, h₂, ih hNW hm']

/-- The automorphism `1 + X` of the underlying `R`-module. -/
private def oneAddX (M : (nilModules R).FullSubcategory) : res R M.obj ≃ₗ[R] res R M.obj :=
  let N := Algebra.lsmul R R (res R M.obj) (X : R[X])
  have hN : IsNilpotent N := by
    obtain ⟨_, m, hm⟩ := M.property
    refine ⟨m, ?_⟩
    unfold N
    rw [← map_pow]
    refine LinearMap.ext fun x => ?_
    rw [Algebra.lsmul_coe, LinearMap.zero_apply]
    -- The `R[X]`-action on `res R M.obj` is the original action on `M.obj`.
    exact hm x
  hN.oneAddLinearEquiv

private theorem oneAddX_apply_res (M : (nilModules R).FullSubcategory) (x : res R M.obj) :
    oneAddX R M x = x + (X : R[X]) • x :=
  IsNilpotent.oneAddLinearEquiv_apply (M := res R M.obj) _ x

private theorem oneAddX_apply (M : (nilModules R).FullSubcategory) (x : M.obj) :
    oneAddX R M x = (x + (X : R[X]) • x : M.obj) :=
  -- The carrier of `res R M.obj` is that of `M.obj`.
  oneAddX_apply_res R M x

private theorem oneAddX_naturality (M N : (nilModules R).FullSubcategory)
    (f : M.obj ⟶ N.obj) (x : res R M.obj) :
    resMap R f (oneAddX R M x) = oneAddX R N (resMap R f x) := by
  rw [oneAddX_apply_res, oneAddX_apply_res, map_add, resMap_X_smul]

/-- The class of `1 + X` in `K₁(R)` of a module projective over `R`, as an additive invariant. -/
private def unipotentInvariant : ExactK0.AdditiveInvariant
    ((nilStructure R).fullSubcategory (projectiveModules R)
      (isExtensionClosed_projectiveModules R)) (Additive (AlgebraicK1 R)) where
  obj M := .ofMul (ofLinearEquiv (oneAddX R M.obj))
  map_conflation S hS := by
    rw [ExactStructure.fullSubcategory_conflation_iff] at hS
    obtain ⟨hf, hg, hfg⟩ := exact_of_conflation R hS
    rw [← ofMul_mul]
    refine congrArg Additive.ofMul (ofLinearEquiv_eq_mul_of_exact
      (P' := res R S.X₁.obj.obj) (P := res R S.X₂.obj.obj) (P'' := res R S.X₃.obj.obj)
      (f := resMap R S.f.hom.hom) (g := resMap R S.g.hom.hom) hf hg hfg (fun x => ?_)
      fun x => ?_)
    · exact (oneAddX_naturality R S.X₁.obj S.X₂.obj S.f.hom.hom x).symm
    · exact oneAddX_naturality R S.X₂.obj S.X₃.obj S.g.hom.hom x

variable {R}

/-- **Unipotent automorphisms have trivial class in `K₁` of a regular ring**: if `R` is
Noetherian and every finitely generated `R`-module has finite projective dimension, then an
automorphism `a` of a finitely generated projective module with `a - 1` nilpotent has trivial class
in `K₁(R)`. -/
theorem ofLinearEquiv_eq_one_of_isNilpotent_sub_one [IsNoetherianRing R]
    (hR : ∀ M : ModuleCat.{u} R, Module.Finite R M → ∃ n, HasProjectiveDimensionLE M n)
    {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (a : P ≃ₗ[R] P) (ha : IsNilpotent ((a : Module.End R P) - 1)) : ofLinearEquiv a = 1 := by
  have := isResolving_projectiveModules R hR
  let ψ : ExactK0.{u} ((nilStructure R).resolvingSubcategory (projectiveModules R)) →+
      Additive (AlgebraicK1 R) := ExactK0.lift (unipotentInvariant R)
  let φ := ψ.comp
    (ExactStructure.IsResolving.resolutionEquiv.{u, u, u + 1} (nilStructure R)
      (projectiveModules R)).symm.toAddMonoidHom
  let e (N : Module.End R P) : P ≃ₗ[R] res R (ModuleCat.of R[X] (Module.AEval' N)) :=
    (Module.AEval'.of N).trans
      (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := R[X])
        (Module.AEval' N)).symm.toLinearEquiv
  have key (N : Module.End R P) (hN : IsNilpotent N) (b : P ≃ₗ[R] P)
      (hb : ∀ x, b x = x + N x) :
      φ (ExactK0.of (ofEnd R P N hN)) = .ofMul (ofLinearEquiv b) := by
    have : Module.Finite R (res R (ModuleCat.of R[X] (Module.AEval' N))) :=
      Module.Finite.equiv (e N)
    have : Module.Projective R (res R (ModuleCat.of R[X] (Module.AEval' N))) :=
      Module.Projective.of_equiv (e N)
    -- `(ofEnd R P N hN).obj` is `ModuleCat.of R[X] (Module.AEval' N)` by definition.
    have hP : projectiveModules R (ofEnd R P N hN) := (projectiveModules_iff R).mpr this
    have : φ (ExactK0.of (ofEnd R P N hN)) =
        .ofMul (ofLinearEquiv (oneAddX R (ofEnd R P N hN))) := by
      have h := ExactStructure.IsResolving.resolutionEquiv_of.{u, u, u + 1} (nilStructure R)
        (projectiveModules R) ⟨_, hP⟩
      rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ← h, AddEquiv.symm_apply_apply]
      exact ExactK0.lift_of (unipotentInvariant R) _
    rw [this]
    refine congrArg Additive.ofMul (ofLinearEquiv_congr (e N) fun x => ?_).symm
    have he (y : P) : e N y = Module.AEval'.of N y :=
      ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (R := R) (S := R[X])
        (Module.AEval' N) (Module.AEval'.of N y)
    rw [he, he, oneAddX_apply, Module.AEval'.X_smul_of, hb, map_add]
  have h := congrArg φ (of_ofEnd_eq_of_zero R (V := P) ha)
  rw [key _ ha a fun x => by simp, key 0 .zero 1 fun x => by simp, ofLinearEquiv_one] at h
  exact Additive.ofMul.injective h

end TauCeti.AlgebraicK1
