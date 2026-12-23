/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.FreeTrace
public import TauCeti.NumberTheory.HeckeRing.ToFunction
public import TauCeti.NumberTheory.HeckeRing.GLn.FiniteAdeleRing.Regular
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.CountTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.Neat
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Pair
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.FiniteClasses
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel

/-!
# Definite forms on frames, and the trace of the Hecke ring on them

Let `E` be a CM field with a CM type `Φ` and a base embedding `φ₀ ∈ Φ`, `K(𝔑)` the principal level
of an ideal `𝔑` in the unitary similitudes, and `ξ` a representation of `GL_n(E)` on `W`. A
**definite frame** is an `x ∈ GL_n(𝔸_f)` such that `(x, 1)` is a signed frame
(`TauCeti.IsSignedFrame`): `x` is a frame for a matrix that is positive definite at every embedding
of `Φ`. The **definite forms** of level `𝔑` with values in `ξ` are the functions
`ψ : GL_n(𝔸_f) → W` with `ψ(z x) = ξ(z) ψ(x)` for `z ∈ GL_n(E)`, `ψ(x k) = ψ(x)` for `k ∈ K(𝔑)`, and
`ψ(x) = 0` unless `x` is a definite frame.

Unitary similitudes preserve definite frames, so the Hecke ring `𝕋` of the pair `(K(𝔑), GU⁺)` acts
on the definite forms by right translation. At a neat level `GL_n(E)` acts freely on the cosets
`x K(𝔑)` of definite frames, and these form finitely many classes `x_c` (at every nonzero level);
so the space is finite-dimensional and the trace of `f ∈ 𝕋` is `∑_c ∑_z f(x_c⁻¹ z x_c) tr ξ(z)`.
For a regular `f`, this is the sum of the definite count terms (`TauCeti.countTerm` with `ℓ = 1`)
over the orbits of marked triples, for any weight `ω` with `tr ξ(y⁻¹) = ∑_μ ω(char y, μ)`.

## Main definitions

* `TauCeti.definiteForms Φ φ₀ 𝔑 ξ`: the definite forms, as a submodule over the Hecke ring of the
  `K(𝔑)`-invariants of the representation of `GL_n(𝔸_f)` coinduced from `ξ`.
* `TauCeti.definiteForms.toFun Φ φ₀ 𝔑 ξ`: the definite forms as functions `GL_n(𝔸_f) → W`.
* `TauCeti.DefiniteClass Φ φ₀ n 𝔑`: the double cosets `GL_n(E) x K(𝔑)` of definite frames.

## Main results

* `TauCeti.finite_definiteClass`: there are finitely many definite classes, at a nonzero level.
* `TauCeti.moduleFinite_definiteForms`: the space is finitely generated, at a nonzero level, when
  the coefficients are noetherian.
* `TauCeti.IsNeatLevel.trace_definiteForms_eq_finsum`: the trace formula.
* `TauCeti.IsNeatLevel.finite_support_countTerm_one`: finitely many orbits of marked triples have a
  nonzero definite count term.
* `TauCeti.IsNeatLevel.trace_definiteForms_eq_finsum_countTerm`: the trace of a regular element as a
  sum of definite count terms.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/TraceFormula/DefiniteTrace.lean` (`New.Variety.definiteForms`,
  `New.Variety.definiteForms.rep`, `New.Variety.finite_definiteForms`,
  `New.Variety.trace_definiteForms_eq_finsum_definiteClass`,
  `New.Variety.finite_support_countTerm_definite`,
  `New.Variety.trace_definiteForms_eq_finsum_countTerm`); Apache 2.0, Copyright 2026 Anthropic, PBC,
  descended from https://github.com/lsernau/grh-lean. Here the coefficients are any commutative
  ring (a field for the traces), and the Hecke algebra is Tau Ceti's Hecke ring of the pair
  `(K(𝔑), GU⁺)`.
-/

public section
noncomputable section

open HeckeCosetModule (toFunction)
open DoubleCoset IsDedekindDomain Matrix NumberField Polynomial Representation
open scoped HeckeCosetModule NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E) (φ₀ : Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The space of definite forms -/

section Forms

variable {A W : Type*} [CommRing A] [AddCommGroup W] [Module A W] (𝔑 : Ideal (𝓞 E))
  (ξ : Representation A (GL n E) W)

/-- The **definite forms** of level `𝔑` with values in `ξ`: the functions
`ψ : GL_n(𝔸_f) → W` with `ψ(z x) = ξ(z) ψ(x)` for `z ∈ GL_n(E)`, right invariant under `K(𝔑)`, with
`ψ(x) = 0` unless `(x, 1)` is a signed frame. They form a submodule, over the Hecke ring of
`(K(𝔑), GU⁺)`, of the `K(𝔑)`-invariants of the representation coinduced from `ξ`. -/
def definiteForms : Submodule
    (𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) A)
    (invariants ((coind (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])) ξ).comp
      (similitudePrincipalLevel E n 𝔑).subtype)) where
  carrier := {ψ | ∀ x, ¬ IsSignedFrame Φ φ₀ x 1 →
    (ψ : coindV (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])) ξ) x = 0}
  add_mem' hψ hψ' x hx := by simp [hψ x hx, hψ' x hx]
  zero_mem' x _ := by simp
  smul_mem' f ψ hψ x hx := by
    rw [HeckeCosetModule.coe_smul_invariants_coind_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
    by_cases hq : q.out ∈ unitarySimilitudesPlus E n
    · rw [hψ _ fun h ↦ hx ?_, smul_zero]
      simpa using (isSignedFrame_one_map_mul_mul_iff 1 (unitarySimilitudesPlus_le hq)).1
        (by simpa using h)
    · have hle := similitudePrincipalLevel_le_unitarySimilitudesPlus (n := n) 𝔑
      rw [HeckeCosetModule.toFunction_apply,
        HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_of_notMem hle hle f hq, zero_smul]

variable {Φ φ₀ 𝔑 ξ}

/-- An invariant equivariant function is a definite form exactly when it vanishes off the definite
frames. -/
theorem mem_definiteForms_iff
    {ψ : invariants ((coind (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])) ξ).comp
      (similitudePrincipalLevel E n 𝔑).subtype)} :
    ψ ∈ definiteForms Φ φ₀ 𝔑 ξ ↔ ∀ x, ¬ IsSignedFrame Φ φ₀ x 1 →
      (ψ : coindV (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])) ξ) x = 0 :=
  Iff.rfl

variable (Φ φ₀ 𝔑 ξ) in
/-- The definite forms as functions `GL_n(𝔸_f) → W`. -/
def definiteForms.toFun : definiteForms Φ φ₀ 𝔑 ξ →ₗ[A] GL n 𝔸ᶠ[E] → W :=
  (coindV _ ξ).subtype ∘ₗ (invariants _).subtype ∘ₗ
    (definiteForms Φ φ₀ 𝔑 ξ).subtype.restrictScalars A

/-- The value of a definite form at `x`. -/
@[simp]
theorem definiteForms.toFun_apply (ψ : definiteForms Φ φ₀ 𝔑 ξ) (x : GL n 𝔸ᶠ[E]) :
    definiteForms.toFun Φ φ₀ 𝔑 ξ ψ x =
      (ψ.val : coindV (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])) ξ) x :=
  (rfl)

theorem definiteForms.toFun_injective : Function.Injective (definiteForms.toFun Φ φ₀ 𝔑 ξ) :=
  fun ψ ψ' h ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    simpa only [toFun_apply] using congrFun h x

/-- The functions that are definite forms. -/
theorem definiteForms.mem_range_toFun_iff {F : GL n 𝔸ᶠ[E] → W} :
    F ∈ LinearMap.range (definiteForms.toFun Φ φ₀ 𝔑 ξ) ↔
      F ∈ coindV (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])) ξ ∧
        (∀ g ∈ {x | ¬ IsSignedFrame Φ φ₀ x 1}, F g = 0) ∧
          ∀ g, ∀ k ∈ similitudePrincipalLevel E n 𝔑, F (g * k) = F g := by
  constructor
  · rintro ⟨ψ, rfl⟩
    have h_fun : definiteForms.toFun Φ φ₀ 𝔑 ξ ψ =
        (ψ.val : coindV (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])) ξ) :=
      funext (toFun_apply ψ)
    refine ⟨?_, fun g hg ↦ ?_, fun g k hk ↦ ?_⟩
    · rw [h_fun]
      exact Subtype.property _
    · rw [toFun_apply]
      exact ψ.property g hg
    · -- `ψ` is invariant under `k`, which acts by right translation
      have h_inv := (mem_invariants _ _).1 ψ.val.property ⟨k, hk⟩
      rw [toFun_apply, toFun_apply, ← coe_coind_apply]
      exact congrArg (fun v : coindV _ ξ ↦ v g) h_inv
  · rintro ⟨h_equiv, h_zero, h_inv⟩
    refine ⟨⟨⟨⟨F, h_equiv⟩, (mem_invariants _ _).2 fun k ↦ Subtype.ext (funext fun g ↦ ?_)⟩,
      h_zero⟩, funext fun x ↦ toFun_apply _ x⟩
    exact (coe_coind_apply ..).trans (h_inv g k k.property)

/-- The Hecke ring acts on definite forms by right translation:
`(f • ψ)(x) = ∑_{g K(𝔑)} f(g) ψ(x g)`. -/
theorem definiteForms.toFun_smul
    (f : 𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) A)
    (ψ : definiteForms Φ φ₀ 𝔑 ξ) (x : GL n 𝔸ᶠ[E]) :
    definiteForms.toFun Φ φ₀ 𝔑 ξ (f • ψ) x =
      ∑ᶠ q : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑,
        toFunction f q.out •
          definiteForms.toFun Φ φ₀ 𝔑 ξ ψ (x * q.out) := by
  rw [toFun_apply, Submodule.coe_smul, HeckeCosetModule.coe_smul_invariants_coind_apply]
  simp only [toFun_apply]

end Forms

/-! ### Definite classes at a neat level -/

section Trace

variable {Φ φ₀} {𝔑 : Ideal (𝓞 E)}

variable (Φ φ₀ n 𝔑) in
/-- The **definite classes** of level `𝔑`: the double cosets `GL_n(E) x K(𝔑)` of definite frames. -/
abbrev DefiniteClass : Type _ :=
  ClassOff (GeneralLinearGroup.map (n := n) (algebraMap E 𝔸ᶠ[E])) (similitudePrincipalLevel E n 𝔑)
    {x | ¬ IsSignedFrame Φ φ₀ x 1}

private theorem map_mul_mul_mem_iff (z : GL n E) (x : GL n 𝔸ᶠ[E])
    (k : GL n 𝔸ᶠ[E]) (hk : k ∈ similitudePrincipalLevel E n 𝔑) :
    GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x * k ∈ {x | ¬ IsSignedFrame Φ φ₀ x 1} ↔
      x ∈ {x | ¬ IsSignedFrame Φ φ₀ x 1} :=
  not_congr (isSignedFrame_one_map_mul_mul_iff z (similitudePrincipalLevel_le 𝔑 hk))

/-- At a nonzero level the definite frames form finitely many classes. -/
private theorem finite_image_compl (h𝔑 : 𝔑 ≠ ⊥) :
    (DoubleCoset.mk (GeneralLinearGroup.map (n := n) (algebraMap E 𝔸ᶠ[E])).range
      (similitudePrincipalLevel E n 𝔑) '' {x | ¬ IsSignedFrame Φ φ₀ x 1}ᶜ).Finite := by
  have h := finite_doubleCosetMk_image_setOf_isSignedFrame_one (Φ := Φ) (φ₀ := φ₀)
    (FiniteAdeleRing.isOpen_principalLevel E n h𝔑)
  rw [← similitudePrincipalLevel_def] at h
  have h_compl : {x : GL n 𝔸ᶠ[E] | ¬ IsSignedFrame Φ φ₀ x 1}ᶜ = {x | IsSignedFrame Φ φ₀ x 1} :=
    Set.ext fun _ ↦ not_not
  rwa [h_compl]

/-- **There are finitely many definite classes** at a nonzero level. -/
theorem finite_definiteClass (h𝔑 : 𝔑 ≠ ⊥) : Finite (DefiniteClass Φ φ₀ n 𝔑) :=
  ClassOff.finite (finite_image_compl h𝔑)

/-- **The definite forms are finitely generated** at a nonzero level, for a representation `ξ` on
a noetherian module; over a field, they are finite-dimensional when `ξ` is. -/
theorem moduleFinite_definiteForms {A W : Type*} [CommRing A] [AddCommGroup W] [Module A W]
    [IsNoetherian A W] (h𝔑 : 𝔑 ≠ ⊥) (ξ : Representation A (GL n E) W) :
    Module.Finite A (definiteForms Φ φ₀ 𝔑 ξ) := by
  have h_range (ψ : definiteForms Φ φ₀ 𝔑 ξ) :=
    (definiteForms.mem_range_toFun_iff (Φ := Φ) (φ₀ := φ₀) (𝔑 := 𝔑) (ξ := ξ)).1 ⟨ψ, rfl⟩
  have := isNoetherian_of_finite_image_compl (M := definiteForms Φ φ₀ 𝔑 ξ) (ρ := ξ)
    (definiteForms.toFun Φ φ₀ 𝔑 ξ) definiteForms.toFun_injective h_range (finite_image_compl h𝔑)
  exact Module.IsNoetherian.finite A _

namespace IsNeatLevel

variable (h𝔑 : IsNeatLevel Φ φ₀ n 𝔑)
include h𝔑

/-- At a neat level `GL_n(E)` acts freely on the cosets of definite frames. -/
private theorem eq_one_of_conj_mem (x : GL n 𝔸ᶠ[E]) (hx : x ∉ {x | ¬ IsSignedFrame Φ φ₀ x 1})
    (z : GL n E) (hz : x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x ∈
      similitudePrincipalLevel E n 𝔑) : z = 1 :=
  (isNeatLevel_iff.1 h𝔑).2 (not_not.1 hx) hz (by rw [smul_one])

variable {A W : Type*} [Field A] [AddCommGroup W] [Module A W] [Module.Finite A W]
  (ξ : Representation A (GL n E) W)

/-- **The trace of the Hecke ring on definite forms**: at a neat level `𝔑`, the trace of `f` is
`∑_c ∑_z f(x_c⁻¹ z x_c) tr ξ(z)`, summed over the definite classes `c`, with chosen representatives
`x_c`, and over `z ∈ GL_n(E)`; here `f` is read as the function `∑_D f(D) 1_D` on `GL_n(𝔸_f)`
(`HeckeCosetModule.toFunction`). -/
theorem trace_definiteForms_eq_finsum
    (f : 𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) A) :
    LinearMap.trace A (definiteForms Φ φ₀ 𝔑 ξ) (Algebra.lsmul A A _ f) =
      ∑ᶠ (c : DefiniteClass Φ φ₀ n 𝔑) (z : GL n E),
        toFunction f (c.val.out⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * c.val.out) *
          LinearMap.trace A W (ξ z) := by
  -- the group structure is stated through `A`: it is not found through the Hecke ring
  let _ : AddCommGroup (definiteForms Φ φ₀ 𝔑 ξ) := Module.addCommMonoidToAddCommGroup A
  have h_inj := definiteForms.toFun_injective (Φ := Φ) (φ₀ := φ₀) (𝔑 := 𝔑) (ξ := ξ)
  have h_range (F : GL n 𝔸ᶠ[E] → W) :=
    definiteForms.mem_range_toFun_iff (Φ := Φ) (φ₀ := φ₀) (𝔑 := 𝔑) (ξ := ξ) (F := F)
  exact trace_eq_finsum_classOff (M := definiteForms Φ φ₀ 𝔑 ξ) (ρ := ξ)
    (definiteForms.toFun Φ φ₀ 𝔑 ξ) h_inj h_range map_mul_mul_mem_iff
    h𝔑.eq_one_of_conj_mem (finite_image_compl (isNeatLevel_iff.1 h𝔑).1)
    (fun g _ hk ↦ f.toFunction_mul_right g hk) (by
      simpa only [← HeckeCosetModule.toFunction_apply] using
        HeckeCosetModule.finite_support_sum_mul_indicator_doubleCoset_on_quotient f
          fun _ _ ↦ inferInstance)
    fun ψ x ↦ definiteForms.toFun_smul f ψ x

end IsNeatLevel

end Trace

/-! ### Definite count terms -/

section CountTerm

variable {Φ φ₀} {𝔑 : Ideal (𝓞 E)}

/-- The orbit of the marked triple `(x_c K(𝔑), z⁻¹, μ)`, for a definite class `c` with chosen
representative `x_c`, a matrix `z ∈ GL_n(E)` and a mark `μ`. -/
private def definiteOrbit (p : DefiniteClass Φ φ₀ n 𝔑 × GL n E × n) :
    MulAction.orbitRel.Quotient (GL n E)
      (MarkedTriple n E (GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) n) :=
  ⟦⟨(p.1.val.out : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑), p.2.1⁻¹, p.2.2⟩⟧

variable {R : Type*} [Semiring R]
  (f : 𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) R) (ω : E[X] → n → R)

open Classical in
/-- The definite count term of the orbit of `(x K(𝔑), y, μ)`. -/
private theorem countTerm_one_mk (x : GL n 𝔸ᶠ[E]) (y : GL n E) (μ : n) :
    countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑) (fun _ _ ↦ 1) (toFunction f) ω
      ⟦⟨(x : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑), y, μ⟩⟧ =
      if IsSignedFrame Φ φ₀ x 1 then
        toFunction f (x⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y)⁻¹ * x) *
          ω (y : Matrix n n E).charpoly μ
      else 0 :=
  countTerm_mk (similitudePrincipalLevel_le 𝔑) (fun _ _ _ ↦ (smul_one _).symm)
    (fun _ hk g ↦ by
      rw [HeckeCosetModule.toFunction_apply, HeckeCosetModule.toFunction_apply,
        HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_mul_mul f (inv_mem hk) hk g])
    ω x y μ

/-- The definite count term of the orbit of `(x_c K(𝔑), z⁻¹, μ)`. -/
private theorem countTerm_definiteOrbit (c : DefiniteClass Φ φ₀ n 𝔑) (z : GL n E) (μ : n) :
    countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑) (fun _ _ ↦ 1) (toFunction f) ω
      (definiteOrbit (c, z, μ)) =
      toFunction f
        (c.val.out⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * c.val.out) *
          ω ((z⁻¹ : GL n E) : Matrix n n E).charpoly μ := by
  rw [definiteOrbit, countTerm_one_mk, ite_eq_left (not_not.1 c.property), map_inv, inv_inv]

/-- An orbit with a nonzero definite count term is the orbit of some `(x_c K(𝔑), z⁻¹, μ)`. -/
private theorem support_countTerm_one_subset :
    Function.support (countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑) (fun _ _ ↦ 1)
      (toFunction f) ω) ⊆ Set.range (definiteOrbit (Φ := Φ) (φ₀ := φ₀) (n := n) (𝔑 := 𝔑)) := by
  intro c hc
  induction c using Quotient.inductionOn with | _ t
  obtain ⟨q, y, μ⟩ := t
  induction q using QuotientGroup.induction_on with | _ x
  have hx : IsSignedFrame Φ φ₀ x 1 := by
    by_contra hx
    exact hc (by rw [countTerm_one_mk, ite_eq_right hx])
  -- `x K = ι(z) x_c K` for some class `c`
  obtain ⟨_, ⟨z, rfl⟩, k, hk, h_out⟩ := DoubleCoset.mk_out_eq_mul
    (GeneralLinearGroup.map (n := n) (algebraMap E 𝔸ᶠ[E])).range
    (similitudePrincipalLevel E n 𝔑) x
  have hc' : IsSignedFrame Φ φ₀ (DoubleCoset.mk (GeneralLinearGroup.map (n := n)
      (algebraMap E 𝔸ᶠ[E])).range (similitudePrincipalLevel E n 𝔑) x).out 1 := by
    rw [h_out]
    exact (isSignedFrame_one_map_mul_mul_iff z (similitudePrincipalLevel_le 𝔑 hk)).2 hx
  refine ⟨(⟨_, not_not.2 hc'⟩, (z * y * z⁻¹)⁻¹, μ), Quotient.sound ⟨z, ?_⟩⟩
  refine MarkedTriple.ext ?_ (by simp) rfl
  simp only [MarkedTriple.smul_pt, MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [h_out]
  exact (QuotientGroup.mk_mul_of_mem _ hk).symm

namespace IsNeatLevel

variable (h𝔑 : IsNeatLevel Φ φ₀ n 𝔑)
include h𝔑

/-- At a neat level the orbits of the triples `(x_c K(𝔑), z⁻¹, μ)` are distinct. -/
private theorem definiteOrbit_injective :
    Function.Injective (definiteOrbit (Φ := Φ) (φ₀ := φ₀) (n := n) (𝔑 := 𝔑)) := by
  rintro ⟨c, z, μ⟩ ⟨c', z', μ'⟩ h
  obtain ⟨γ, hγ⟩ := Quotient.exact h
  have h_pt := congrArg MarkedTriple.pt hγ
  simp only [MarkedTriple.smul_pt, MulAction.Quotient.smul_mk, smul_eq_mul] at h_pt
  have h_mem := QuotientGroup.eq.1 h_pt.symm
  -- both `(c, 1)` and `(c', γ)` describe the coset of `x_c`
  have h_eq := (ClassOff.existsUnique_mem map_mul_mul_mem_iff h𝔑.eq_one_of_conj_mem
    c.property).unique (y₁ := (c, 1)) (y₂ := (c', γ)) (by simp [one_mem]) h_mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
  have h_elt := congrArg MarkedTriple.elt hγ
  have h_mark := congrArg MarkedTriple.mark hγ
  simp only [MarkedTriple.smul_elt, MarkedTriple.smul_mark, one_mul, inv_one, mul_one,
    _root_.inv_inj] at h_elt h_mark
  rw [h_elt, h_mark]

/-- **Finitely many orbits of marked triples have a nonzero definite count term** at a neat
level. -/
theorem finite_support_countTerm_one :
    (Function.support (countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑) (fun _ _ ↦ 1)
      (toFunction f) ω)).Finite := by
  have := finite_definiteClass (Φ := Φ) (φ₀ := φ₀) (n := n) (isNeatLevel_iff.1 h𝔑).1
  have h_fin : (Function.support fun q : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑 ↦
      toFunction f q.out).Finite := by
    simpa only [← HeckeCosetModule.toFunction_apply] using
      HeckeCosetModule.finite_support_sum_mul_indicator_doubleCoset_on_quotient f
        fun _ _ ↦ inferInstance
  -- for each class `c` the cosets `x_c⁻¹ ι(z) x_c K` are distinct
  have h_fibre (c : DefiniteClass Φ φ₀ n 𝔑) : {z : GL n E | toFunction f
      (c.val.out⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * c.val.out) ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun z ↦ ((c.val.out⁻¹ *
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * c.val.out : GL n 𝔸ᶠ[E]) :
        GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑))
      (h_fin.subset ?_) fun z _ z' _ h ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [Function.mem_support]
      exact (QuotientGroup.apply_out_mk (fun g _ hk ↦ f.toFunction_mul_right g hk) _).trans_ne hz
    · refine inv_mul_eq_one.1 (h𝔑.eq_one_of_conj_mem c.val.out c.property _ ?_)
      simpa [mul_assoc] using QuotientGroup.eq.1 h
  refine ((Set.finite_iUnion fun c ↦ ((h_fibre c).prod Set.finite_univ).image
    (Prod.mk c)).image definiteOrbit).subset fun o ho ↦ ?_
  obtain ⟨⟨c, z, μ⟩, rfl⟩ := support_countTerm_one_subset f ω ho
  rw [Function.mem_support, countTerm_definiteOrbit] at ho
  exact ⟨_, Set.mem_iUnion.2 ⟨c, (z, μ), ⟨left_ne_zero_of_mul ho, Set.mem_univ μ⟩, rfl⟩, rfl⟩

/-- **The trace on definite forms as a sum of count terms**: at a neat level `𝔑`, let `f` be a
regular element of the Hecke ring, and let `ω` satisfy `tr ξ(y⁻¹) = ∑_μ ω(char y, μ)` whenever the
characteristic polynomial of `y` is separable. Then the trace of `f` on the definite forms is the
sum over all orbits of marked triples of the definite count terms. -/
theorem trace_definiteForms_eq_finsum_countTerm {A W : Type*} [Field A] [AddCommGroup W]
    [Module A W] [Module.Finite A W] (ξ : Representation A (GL n E) W)
    {f : 𝕋 (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑) A}
    (hf : HeckeRing.IsRegularHecke f) {ω : E[X] → n → A}
    (hω : ∀ y : GL n E, (y : Matrix n n E).charpoly.Separable →
      LinearMap.trace A W (ξ y⁻¹) = ∑ μ, ω (y : Matrix n n E).charpoly μ) :
    LinearMap.trace A (definiteForms Φ φ₀ 𝔑 ξ) (Algebra.lsmul A A _ f) =
      ∑ᶠ o, countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑) (fun _ _ ↦ 1)
        (toFunction f) ω o := by
  have h_orbits : ∑ᶠ o, countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑) (fun _ _ ↦ 1)
      (toFunction f) ω o = ∑ᶠ (c : DefiniteClass Φ φ₀ n 𝔑) (z : GL n E) (μ : n),
        countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑) (fun _ _ ↦ 1) (toFunction f) ω
          (definiteOrbit (c, z, μ)) := by
    rw [← finsum_curry₃ (fun p ↦ countTerm Φ φ₀ (similitudePrincipalLevel E n 𝔑) (fun _ _ ↦ 1)
        (toFunction f) ω (definiteOrbit p))
        ((h𝔑.finite_support_countTerm_one f ω).preimage h𝔑.definiteOrbit_injective.injOn),
      ← finsum_mem_range h𝔑.definiteOrbit_injective, finsum_mem_def,
      Set.indicator_eq_self.2 (support_countTerm_one_subset f ω)]
  rw [h𝔑.trace_definiteForms_eq_finsum, h_orbits]
  refine finsum_congr fun c ↦ finsum_congr fun z ↦ ?_
  simp only [countTerm_definiteOrbit, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
  by_cases h : toFunction f
      (c.val.out⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * c.val.out) = 0
  · simp only [h, zero_mul]
  · -- `f` is regular, so the characteristic polynomial of `z⁻¹` is separable
    obtain ⟨D, hD, h_mem⟩ := HeckeCosetModule.exists_mem_toSet_of_toFunction_ne_zero h
    have h_sep : ((z⁻¹ : GL n E) : Matrix n n E).charpoly.Separable :=
      HeckeRing.isRegularHecke_iff.1 hf hD (x := c.val.out) (by rwa [map_inv, inv_inv])
    rw [← hω z⁻¹ h_sep, inv_inv]

end IsNeatLevel

end CountTerm

end TauCeti
