/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.Algebra.ValuativeRel.Completion
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.LocalField.Unramified.ZHat
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
public import TauCeti.Topology.Algebra.UniformRing

/-!
# The completed maximal unramified extension `Breve E`

Let `E` be a nonarchimedean local field with residue field of cardinality `q`. This file
constructs the completion `Breve E` of the maximal unramified extension `E^{ur}` of `E`, together
with its arithmetic Frobenius `σ`.

The maximal unramified extension is taken inside the algebraic closure,
`TauCeti.MaxUnramifiedCompletion.Unramified E = TauCeti.maximalUnramifiedExtension E
(AlgebraicClosure E)`. As an algebraic extension of `E` it carries the spectral norm, the unique
absolute value extending the normalized absolute value of `E`, and the corresponding valuative
relation and topology (`TauCeti.algebraicExtensionNormedField`). These are installed here as
instances, so that `TauCeti.MaxUnramifiedCompletion.Breve E` is simply the uniform completion
`UniformSpace.Completion (Unramified E)`. It is a complete field with a valuative relation
extending those of `E^{ur}` and of `E`, and its valuative topology is its own topology; all of
this comes from Mathlib's theory of valuative completions.

Every automorphism of `E^{ur}/E` preserves the valuation, so it is uniformly continuous and
extends uniquely to a continuous `E`-algebra automorphism of `Breve E`. This gives the action
`TauCeti.MaxUnramifiedCompletion.galAction` of `Gal(E^{ur}/E)` on `Breve E`, and the Frobenius
`σ` of `Breve E` is the extension `TauCeti.MaxUnramifiedCompletion.frobenius` of the arithmetic
Frobenius of `E^{ur}`, which raises every root of every polynomial `X^{q^n} − X` with `n ≠ 0` to
the `q`-th power. The field `Breve E` with its Frobenius is the base over which the structure
theory of reductive groups over a local field (Bruhat–Tits theory, the Kottwitz homomorphism,
isocrystals) is developed.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.Unramified E`: the maximal unramified extension `E^{ur}` of `E`
  inside its algebraic closure.
* `TauCeti.MaxUnramifiedCompletion.unramifiedFrobenius E`: the arithmetic Frobenius of `E^{ur}/E`.
* `TauCeti.MaxUnramifiedCompletion.Breve E`: the completion of `E^{ur}`.
* `TauCeti.MaxUnramifiedCompletion.unramifiedExtensionEmbedding E n`: the embedding of the
  unramified extension `E_n` into `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.galAction`: the action of `Gal(E^{ur}/E)` on `Breve E` by
  continuous extension.
* `TauCeti.MaxUnramifiedCompletion.frobenius E`: the arithmetic Frobenius `σ` of `Breve E`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.coe_toAlgHom`: the embedding of `E^{ur}` into `Breve E` as an
  `E`-algebra homomorphism is the map into the completion.
* `TauCeti.MaxUnramifiedCompletion.galAction_coe`, `continuous_galAction`: the action of `τ`
  extends `τ` and is continuous; `galAction_injective`: the action is faithful.
* `TauCeti.MaxUnramifiedCompletion.frobenius_coe`, `continuous_frobenius`: `σ` extends the
  Frobenius of `E^{ur}` and is continuous; `eq_galAction_of_continuous` makes it the unique such
  continuous map.
* `TauCeti.MaxUnramifiedCompletion.frobenius_coe_of_pow_natCard_pow_eq_self`: `σ(ζ) = ζ^q` for every
  root `ζ ∈ E^{ur}` of a polynomial `X^{q^n} − X` with `n ≠ 0`; this is the arithmetic, not the
  geometric, normalization. `frobenius_symm_coe_pow_natCard_of_pow_natCard_pow_eq_self` gives
  `σ⁻¹(ζ^q) = ζ`.
* `TauCeti.MaxUnramifiedCompletion.frobenius_unramifiedExtensionEmbedding`: `σ` restricts to the
  arithmetic Frobenius of `E_n / E`, and
  `TauCeti.MaxUnramifiedCompletion.unramifiedExtensionEmbedding_comp_frobeniusAlgEquiv` states this
  for maps of `E`-algebras.
* `TauCeti.MaxUnramifiedCompletion.frobenius_ne_one`: `σ` is not the identity.
* `TauCeti.MaxUnramifiedCompletion.breveValuativeExtension`,
  `TauCeti.MaxUnramifiedCompletion.breveIsNontrivial`: the valuation of `Breve E` extends that of
  `E` and is nontrivial.

## References

* X. He, *Some results on affine Deligne–Lusztig varieties*, Proc. ICM 2018, §4.3.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  §1.1.
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter III, §5.
-/

public section
noncomputable section

open ValuativeRel UniformSpace IntermediateField

namespace TauCeti.MaxUnramifiedCompletion

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### The maximal unramified extension and its valuation -/

/-- **The maximal unramified extension** `E^{ur}` of a nonarchimedean local field `E`, taken
inside the algebraic closure of `E`: the union of the unramified extensions of all finite degrees,
generated by the roots of the polynomials `X^{q^n} − X`. -/
abbrev Unramified : IntermediateField E (AlgebraicClosure E) :=
  maximalUnramifiedExtension E (AlgebraicClosure E)

/-- The normed-field structure on `E^{ur}` given by the spectral norm, the unique absolute value
extending the normalized absolute value of `E`. -/
instance unramifiedNormedField : NormedField (Unramified E) :=
  algebraicExtensionNormedField E (Unramified E)

/-- The spectral norm of `E^{ur}` is ultrametric. -/
instance unramifiedIsUltrametricDist : IsUltrametricDist (Unramified E) :=
  algebraicExtensionNormedField_isUltrametricDist E (Unramified E)

/-- The valuative relation of `E^{ur}`, comparing spectral norms. By
`TauCeti.algebraicExtensionValuativeRel_eq` it is the only valuative relation on `E^{ur}`
extending that of `E`. -/
instance unramifiedValuativeRel : ValuativeRel (Unramified E) :=
  algebraicExtensionValuativeRel E (Unramified E)

/-- The valuative relation of `E^{ur}` extends that of `E`. -/
instance unramifiedValuativeExtension : ValuativeExtension E (Unramified E) :=
  algebraicExtension_valuativeExtension E (Unramified E)

/-- The topology of the spectral norm of `E^{ur}` is its valuative topology. -/
instance unramifiedIsValuativeTopology : IsValuativeTopology (Unramified E) :=
  algebraicExtension_isValuativeTopology E (Unramified E)

/-- Multiplication by a scalar of `E` is uniformly continuous on `E^{ur}`; this is what makes the
completion of `E^{ur}` an `E`-algebra. -/
instance unramifiedUniformContinuousConstSMul : UniformContinuousConstSMul E (Unramified E) :=
  haveI := IsScalarTower.continuousConstSMul E (Unramified E) (Unramified E)
  uniformContinuousConstSMul_of_continuousConstSMul E (Unramified E)

/-- For an extension `E'` of `E`, multiplication by a scalar of `E` is uniformly continuous on the
maximal unramified extension of `E'`, which makes `Breve E'` an algebra over `E`. -/
instance unramifiedUniformContinuousConstSMulOfAlgebra (E' : Type*) [Field E'] [ValuativeRel E']
    [TopologicalSpace E'] [IsNonarchimedeanLocalField E'] [Algebra E E'] :
    UniformContinuousConstSMul E (Unramified E') where
  uniformContinuous_const_smul c := by
    simpa only [algebraMap_smul] using
      uniformContinuous_const_smul (M := E') (X := Unramified E') (algebraMap E E' c)

/-- **The arithmetic Frobenius of `E^{ur}/E`**: the automorphism raising every root of every
polynomial `X^{q^n} − X`, `n ≠ 0`, to the `q`-th power (see
`TauCeti.maximalUnramifiedFrobenius_apply_of_pow_natCard_pow_eq_self`). -/
abbrev unramifiedFrobenius : Gal(Unramified E/E) :=
  maximalUnramifiedFrobenius E (AlgebraicClosure E)

/-! ### The completion `Breve E` -/

/-- **The completed maximal unramified extension** `Breve E` of a nonarchimedean local field `E`:
the uniform completion of `E^{ur}` for its spectral norm. It is a complete valued field
(`UniformSpace.Completion.valuativeRel`, `UniformSpace.Completion.isValuativeTopology`) and an
algebra over `E` and over `E^{ur}`, the latter embedding densely
(`UniformSpace.Completion.denseRange_coe`). -/
abbrev Breve : Type _ :=
  Completion (Unramified E)

/-- The `𝒪[E]`-module structure of `Breve E` is that of its `𝒪[E]`-algebra structure. Without this
shortcut, instance search first tries to complete an `𝒪[E]`-module structure of `E^{ur}`, by way of
`unramifiedUniformContinuousConstSMulOfAlgebra`; that fails only after a long unification. -/
instance breveModuleInteger : Module 𝒪[E] (Breve E) :=
  Algebra.toModule

/-- The `E`-algebra homomorphism from `E^{ur}` to `Breve E` is the map into the completion. -/
theorem coe_toAlgHom :
    ⇑(IsScalarTower.toAlgHom E (Unramified E) (Breve E)) = ((↑) : Unramified E → Breve E) := by
  ext x
  rw [IsScalarTower.toAlgHom_apply, Completion.algebraMap_def, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The valuative relation of `Breve E` extends that of `E`. -/
instance breveValuativeExtension : ValuativeExtension E (Breve E) :=
  ValuativeExtension.trans E (Unramified E) (Breve E)

/-- The valuation of `Breve E` is nontrivial. -/
instance breveIsNontrivial : IsNontrivial (Breve E) :=
  .of_valuativeExtension E

/-- The algebraic closure of `Breve E` is a tower over `E`. Instance search does not see that the
scalar action of `E` on the completion `Breve E` is the one Mathlib's general instance expects. -/
instance breveAlgebraicClosureIsScalarTower :
    IsScalarTower E (Breve E) (AlgebraicClosure (Breve E)) :=
  AlgebraicClosure.instIsScalarTower (R := E) (S := Breve E) (Breve E)

/-- The embedding of the unramified extension `E_n = unramifiedExtension E (AlgebraicClosure E) n`
into `Breve E`, through `E^{ur}`. For `n ≠ 0` the field `E_n` has degree `n` over `E`, and `E_0` is
`E` itself. -/
def unramifiedExtensionEmbedding (n : ℕ) :
    unramifiedExtension E (AlgebraicClosure E) n →ₐ[E] Breve E :=
  (IsScalarTower.toAlgHom E (Unramified E) (Breve E)).comp
    (inclusion (unramifiedExtension_le_maximalUnramifiedExtension E (AlgebraicClosure E) n))

/-- The embedding of `E_n` into `Breve E` is the inclusion into `E^{ur}`, followed by the map into
the completion. -/
theorem unramifiedExtensionEmbedding_apply (n : ℕ)
    (x : unramifiedExtension E (AlgebraicClosure E) n) :
    unramifiedExtensionEmbedding E n x =
      ((inclusion (unramifiedExtension_le_maximalUnramifiedExtension E (AlgebraicClosure E) n) x :
        Unramified E) : Breve E) :=
  (rfl)

/-! ### The Galois action on `Breve E` -/

variable {E}

/-- **The action of `Gal(E^{ur}/E)` on `Breve E`.** Every automorphism `τ` of `E^{ur}/E` preserves
the valuation, hence is uniformly continuous, and `galAction τ` is its unique extension to a
continuous `E`-algebra automorphism of the completion `Breve E` (`galAction_coe`,
`continuous_galAction`). -/
def galAction : Gal(Unramified E/E) →* (Breve E ≃ₐ[E] Breve E) where
  toFun τ := Completion.mapAlgEquiv τ τ.continuous_of_valuativeExtension
    τ.symm.continuous_of_valuativeExtension
  map_one' := Completion.mapAlgEquiv_refl
  map_mul' τ τ' := Completion.mapAlgEquiv_trans τ' τ _ _ _ _

/-- The action of `τ` on `Breve E` is the extension of `τ` to the completion. -/
theorem galAction_apply (τ : Gal(Unramified E/E)) :
    galAction τ = Completion.mapAlgEquiv τ τ.continuous_of_valuativeExtension
      τ.symm.continuous_of_valuativeExtension :=
  (rfl)

/-- The action of a Galois automorphism `τ` on `Breve E` extends `τ`. -/
@[simp]
theorem galAction_coe (τ : Gal(Unramified E/E)) (x : Unramified E) :
    galAction τ (x : Breve E) = (τ x : Breve E) := by
  rw [galAction_apply, Completion.mapAlgEquiv_coe]

/-- The action of a Galois automorphism on `Breve E` is continuous. -/
@[fun_prop, continuity]
theorem continuous_galAction (τ : Gal(Unramified E/E)) : Continuous (galAction τ) := by
  rw [galAction_apply]
  exact Completion.continuous_mapAlgEquiv _ _ _

/-- The inverse of the action of `τ` on `Breve E` is the action of `τ⁻¹`. This is not a simp
lemma: its right side `galAction τ⁻¹` is rewritten by `map_inv` to `(galAction τ)⁻¹`, which
simp leaves stuck, whereas `galAction_symm_coe` evaluates `(galAction τ).symm` on `E^{ur}`. -/
theorem galAction_symm (τ : Gal(Unramified E/E)) : (galAction τ).symm = galAction τ⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

/-- The inverse of the action of a Galois automorphism `τ` on `Breve E` extends `τ⁻¹`. -/
@[simp]
theorem galAction_symm_coe (τ : Gal(Unramified E/E)) (x : Unramified E) :
    (galAction τ).symm (x : Breve E) = (τ.symm x : Breve E) := by
  rw [galAction_symm, galAction_coe, AlgEquiv.aut_inv]

/-- **Uniqueness of the extension.** A continuous map `Breve E → Breve E` which agrees with a Galois
automorphism `τ` on `E^{ur}` is the action of `τ`. -/
theorem eq_galAction_of_continuous (τ : Gal(Unramified E/E)) {f : Breve E → Breve E}
    (hf : Continuous f) (h : ∀ x : Unramified E, f x = (τ x : Breve E)) : f = galAction τ :=
  Completion.ext hf (continuous_galAction τ) fun x ↦ by rw [h, galAction_coe]

/-- **The Galois action on `Breve E` is faithful.** -/
theorem galAction_injective : Function.Injective (galAction (E := E)) := by
  refine (injective_iff_map_eq_one _).2 fun τ hτ ↦ AlgEquiv.ext fun x ↦ ?_
  simpa using congr($hτ (x : Breve E))

/-! ### Frobenius -/

variable (E) in
/-- **The arithmetic Frobenius `σ` of `Breve E`**: the continuous extension to `Breve E` of the
arithmetic Frobenius of `E^{ur}/E`. It raises every root of every polynomial `X^{q^n} − X` with
`n ≠ 0` to the `q`-th power (`frobenius_coe_of_pow_natCard_pow_eq_self`). -/
def frobenius : Breve E ≃ₐ[E] Breve E :=
  galAction (unramifiedFrobenius E)

variable (E) in
/-- Frobenius on `Breve E` is the action of the arithmetic Frobenius of `E^{ur}`. -/
theorem frobenius_eq_galAction : frobenius E = galAction (unramifiedFrobenius E) :=
  (rfl)

/-- Frobenius on `Breve E` extends the arithmetic Frobenius of `E^{ur}`. -/
@[simp]
theorem frobenius_coe (x : Unramified E) :
    frobenius E (x : Breve E) = (unramifiedFrobenius E x : Breve E) :=
  galAction_coe _ x

/-- Frobenius on `Breve E` is continuous. -/
@[fun_prop, continuity]
theorem continuous_frobenius : Continuous (frobenius E) :=
  continuous_galAction _

/-- The inverse of Frobenius on `Breve E` extends the inverse of the arithmetic Frobenius of
`E^{ur}`. -/
@[simp]
theorem frobenius_symm_coe (x : Unramified E) :
    (frobenius E).symm (x : Breve E) = ((unramifiedFrobenius E).symm x : Breve E) :=
  galAction_symm_coe _ x

section UnramifiedExtension

variable {n : ℕ} [ValuativeRel (unramifiedExtension E (AlgebraicClosure E) n)]
  [TopologicalSpace (unramifiedExtension E (AlgebraicClosure E) n)]
  [IsNonarchimedeanLocalField (unramifiedExtension E (AlgebraicClosure E) n)]
  [ValuativeExtension E (unramifiedExtension E (AlgebraicClosure E) n)]

attribute [local instance] isUnramified_unramifiedExtension

/-- **The arithmetic Frobenius of `Breve E` restricts to the arithmetic Frobenius of `E_n / E`**,
for any structure of nonarchimedean local field on `E_n` compatible with `E`. -/
@[simp]
theorem frobenius_unramifiedExtensionEmbedding
    (x : unramifiedExtension E (AlgebraicClosure E) n) :
    frobenius E (unramifiedExtensionEmbedding E n x) =
      unramifiedExtensionEmbedding E n (frobeniusAlgEquiv (K := E) x) := by
  rw [unramifiedExtensionEmbedding_apply, unramifiedExtensionEmbedding_apply, frobenius_coe]
  exact congrArg _ (Subtype.ext (coe_maximalUnramifiedFrobenius_apply_of_mem x.property))

/-- The arithmetic Frobenius of `Breve E` extends the arithmetic Frobenius of `E_n / E`, as an
equality of maps of `E`-algebras. -/
theorem unramifiedExtensionEmbedding_comp_frobeniusAlgEquiv :
    (unramifiedExtensionEmbedding E n).comp
        ((frobeniusAlgEquiv (K := E) (L := unramifiedExtension E (AlgebraicClosure E) n) :
          _ ≃ₐ[E] _) : _ →ₐ[E] _) =
      (frobenius E : Breve E →ₐ[E] Breve E).comp (unramifiedExtensionEmbedding E n) :=
  AlgHom.ext fun x ↦ (frobenius_unramifiedExtensionEmbedding x).symm

end UnramifiedExtension

/-- **The equation of Frobenius on `Breve E`.** Frobenius raises every root `ζ ∈ E^{ur}` of
`X^{q^n} − X`, for `n ≠ 0`, to the `q`-th power, where `q` is the cardinality of the residue
field of `E`. This pins the arithmetic normalization: geometric Frobenius would send `ζ` to
`ζ^{q^{n-1}}` instead. -/
theorem frobenius_coe_of_pow_natCard_pow_eq_self {ζ : Unramified E} {n : ℕ} (hn : n ≠ 0)
    (hζ : ζ ^ Nat.card 𝓀[E] ^ n = ζ) :
    frobenius E (ζ : Breve E) = (ζ : Breve E) ^ Nat.card 𝓀[E] := by
  rw [frobenius_coe, maximalUnramifiedFrobenius_apply_of_pow_natCard_pow_eq_self hn hζ]
  -- `Completion.coeRingHom` is the coercion `E^{ur} → Breve E` bundled as a ring homomorphism.
  exact map_pow Completion.coeRingHom ζ _

/-- **The equation of inverse Frobenius on `Breve E`.** For every root `ζ ∈ E^{ur}` of
`X^{q^n} − X`, `n ≠ 0`, the inverse of Frobenius sends `ζ^q` back to `ζ`. -/
theorem frobenius_symm_coe_pow_natCard_of_pow_natCard_pow_eq_self {ζ : Unramified E} {n : ℕ}
    (hn : n ≠ 0) (hζ : ζ ^ Nat.card 𝓀[E] ^ n = ζ) :
    (frobenius E).symm ((ζ : Breve E) ^ Nat.card 𝓀[E]) = ζ := by
  rw [← frobenius_coe_of_pow_natCard_pow_eq_self hn hζ, AlgEquiv.symm_apply_apply]

variable (E) in
/-- **Frobenius on `Breve E` is not the identity**, since the arithmetic Frobenius of `E^{ur}` has
infinite order and the Galois action on `Breve E` is faithful. -/
theorem frobenius_ne_one : frobenius E ≠ 1 := by
  rw [frobenius_eq_galAction, ← map_one galAction, galAction_injective.ne_iff]
  exact fun h ↦ not_isOfFinOrder_maximalUnramifiedFrobenius E (AlgebraicClosure E)
    (h ▸ .one : IsOfFinOrder (unramifiedFrobenius E))

end TauCeti.MaxUnramifiedCompletion
