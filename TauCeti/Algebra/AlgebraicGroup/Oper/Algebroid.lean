/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Gauge
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
public import TauCeti.Algebra.Module.SnakeLemma
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Tangent
import TauCeti.Algebra.AlgebraicGroup.Oper.FormallySmooth
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.Derivation.Gauge.Slice
import TauCeti.LinearAlgebra.LinearMap.RegularRestriction

/-!
# The algebroid fibre of an oper and its anchor

Let `G = Spec H` be an affine group scheme with a homomorphism `T → G` from the split torus of a
root datum with a base, let `𝔟` and `𝔫` be the Lie algebras of the dynamic subgroups `P_G(2ρ^∨)` and
`N = U_G(2ρ^∨)` of `G`, and let `D + A` be an oper on the trivial `G`-torsor over a differential
algebra `B`, as in `TauCeti.Algebra.AlgebraicGroup.Oper.Basic`. Its adjoint connection is
`∇_ad x = x′ + [A, x]` (`Derivation.adConnection`). When no adjoint weight pairs to `-1` with
`2ρ^∨`, it maps `𝔫 ⊗ B` into `𝔟 ⊗ B`, and so it induces two maps

```text
∇_ad : 𝔫 ⊗ B → 𝔟 ⊗ B,    ∇_ad : (𝔤/𝔫) ⊗ B → (𝔤/𝔟) ⊗ B.
```

Let `ψ` be the symbol of `A`. The cokernel of the first map classifies the first-order deformations
of `A` with the constant symbol `ψ`, modulo infinitesimal gauge transformations by `N`: the points
of `N(B[ε])` that reduce to the identity modulo `ε`. Points of `N(B)` that fix `D + A` are not
divided out. The kernel of the second, here called the **algebroid fibre** at `D + A`, classifies
the first-order gauge transformations, also reducing to the identity, from the constant deformation
of `A` to a connection with the constant symbol `ψ`, up to composition with the same points of
`N(B[ε])`. These interpretations are proved in `TauCeti.Algebra.AlgebraicGroup.Oper.Deformation`,
together with a comparison, for `ψ = 1`, with the arrows of the isomonodromy groupoid of normalized
opers; this file studies the two modules. The kernel and the cokernel are related by the **anchor**
`x ↦ -∇_ad x = [x, A] - x′`, which is minus the connecting map of the snake lemma. It is part of an
exact sequence

```text
ker ∇_ad → ker (𝔤/𝔫 → 𝔤/𝔟) → coker (𝔫 → 𝔟) → coker ∇_ad
```

(all terms tensored with `B`), whose outer terms are the infinitesimal automorphisms and the
first-order deformations of the connection `D + A`. Over a field of characteristic zero, when
`∑ᵢ fᵢ` belongs to an `sl₂`-triple whose neutral element is the differential of `2ρ^∨`, the first
map is injective and the last map is surjective.

The connection `∇_ad` is linear over the base ring `R` only, so all modules are `R`-modules. For
`B = R⸨t⸩` and `D = d/dt` this is the punctured formal disc.

The computations rest on the description of opers over the dual numbers `B[ε]`: the connection
`A + ε C` has the constant symbol `ψ` exactly when `A` has symbol `ψ` and `C ∈ 𝔟 ⊗ B`.

## Main definitions

* `Derivation.HasOperSymbol.unipotentAdConnection`, `Derivation.HasOperSymbol.quotientAdConnection`:
  the two maps induced by the adjoint connection.
* `Derivation.HasOperSymbol.operAnchor`: the anchor.
* `Derivation.HasOperSymbol.isotropyMap`, `Derivation.HasOperSymbol.cokerForget`: the outer maps of
  the exact sequence.
* `Derivation.HasOperSymbol.algebroidMap`, `Derivation.HasOperSymbol.deformationMap`: base change of
  the source and of the target of the anchor.

## Main results

* `Derivation.hasOperSymbol_dualNumberTangentEquiv_iff`,
  `Derivation.isOper_dualNumberTangentEquiv_iff`: symbols and opers over the dual numbers.
* `Derivation.HasOperSymbol.adConnection_mem_of_mem_unipotent`: `∇_ad` maps `𝔫 ⊗ B` into `𝔟 ⊗ B`.
* `Derivation.HasOperSymbol.exact_isotropyMap_operAnchor`,
  `Derivation.HasOperSymbol.exact_operAnchor_cokerForget`: exactness on both sides of the anchor.
* `Derivation.HasOperSymbol.operAnchor_surjective_iff`: the anchor is surjective exactly when
  `𝔟 ⊗ B` lies in the image of `∇_ad` on `𝔤 ⊗ B`.
* `Derivation.HasOperSymbol.algebroidMap_isotropyMap`,
  `Derivation.HasOperSymbol.operAnchor_algebroidMap`,
  `Derivation.HasOperSymbol.cokerForget_deformationMap`: the maps of the exact sequence commute with
  base change.
* `Derivation.HasOperSymbol.mem_range_algebroidMap_iff`: let `B → C` be an injective map of
  differential algebras. When the solutions `x` of `∇_ad x = y` over `C`, for `y ∈ 𝔟 ⊗ C` coming
  from `B`, come from `B`, so does every element of the algebroid fibre whose anchor comes from
  `B`.
* `IsSl2Triple.sup_range_adConnection_eq_top`, `IsSl2Triple.cokerForget_surjective`: opers are
  transversal to the gauge orbits.
* `IsSl2Triple.disjoint_ker_adConnection`, `IsSl2Triple.isotropyMap_injective`: opers have no
  infinitesimal automorphisms in `𝔫 ⊗ B`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2, equations (4.2) and
  (4.3).
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.
-/

public section

open TauCeti RootPairing WithConv TrivSqZeroExt DualNumber

namespace Derivation

universe u v w x

section DualNumber

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra R B]
  (e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))

/-- For dual-number coefficients `χᵢ = ψᵢ + ε ψ'ᵢ`, the tangent vector `∑ᵢ χᵢ fᵢ` is
`∑ᵢ ψᵢ fᵢ + ε ∑ᵢ ψ'ᵢ fᵢ`. -/
theorem negSimpleTangent_eq_dualNumberTangentEquiv (χ : b.support → B[ε]) :
    negSimpleTangent e χ = dualNumberTangentEquiv
      (negSimpleTangent e fun i ↦ (χ i).fst, negSimpleTangent e fun i ↦ (χ i).snd) := by
  rw [dualNumberTangentEquiv_apply, mapValue_negSimpleTangent, mapValue_negSimpleTangent,
    ← LinearMap.map_smul, ← map_add]
  congr 1
  ext i <;> simp

variable [Finite ι]

/-- **The symbol over the dual numbers.** The tangent vector `A + ε C` over `B[ε]` has symbol `χ`
exactly when `A` has the classical part of `χ` as symbol and `C` the first-order part. -/
theorem hasOperSymbol_dualNumberTangentEquiv_iff {χ : b.support → B[ε]}
    {A C : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    HasOperSymbol e (dualNumberTangentEquiv (A, C)) χ ↔
      HasOperSymbol e A (fun i ↦ (χ i).fst) ∧ HasOperSymbol e C (fun i ↦ (χ i).snd) := by
  rw [hasOperSymbol_iff, negSimpleTangent_eq_dualNumberTangentEquiv, ← map_sub,
    HopfIdeal.dualNumberTangentEquiv_mem_lieSubalgebra_iff, hasOperSymbol_iff, hasOperSymbol_iff,
    Prod.fst_sub, Prod.snd_sub]

/-- **First-order deformations with constant symbol.** The tangent vector `A + ε C` has the constant
symbol `ψ` over `B[ε]` exactly when `A` has symbol `ψ` and `C ∈ 𝔟 ⊗ B`. -/
theorem hasOperSymbol_dualNumberTangentEquiv_inl_iff {ψ : b.support → B}
    {A C : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    HasOperSymbol e (dualNumberTangentEquiv (A, C)) (fun i ↦ inl (ψ i)) ↔
      HasOperSymbol e A ψ ∧ C ∈ (Cocharacter.parabolicDefiningHopfIdeal
        (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := B) := by
  simp only [hasOperSymbol_dualNumberTangentEquiv_iff, fst_inl, snd_inl,
    ← hasOperSymbol_zero_iff (e := e), Pi.zero_def]

/-- **Opers over the dual numbers.** The connection `A + ε C` is an oper over `B[ε]` exactly when
`A` is an oper and `C` has a symbol, that is, `C = ∑ᵢ ψ'ᵢ fᵢ + v` with `v ∈ 𝔟 ⊗ B` and with
arbitrary `ψ'ᵢ ∈ B`. -/
theorem isOper_dualNumberTangentEquiv_iff
    {A C : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    IsOper e (dualNumberTangentEquiv (A, C)) ↔ IsOper e A ∧ ∃ ψ, HasOperSymbol e C ψ := by
  refine ⟨fun h ↦ ⟨by simpa using h.mapValue (fstHom R B B), ?_⟩, fun ⟨hA, ψ', hC⟩ ↦ ?_⟩
  · obtain ⟨χ, hχ⟩ := (isOper_iff e).mp h
    exact ⟨_, ((hasOperSymbol_dualNumberTangentEquiv_iff e).mp hχ).2⟩
  · obtain ⟨ψ, hψ⟩ := (isOper_iff e).mp hA
    have h : HasOperSymbol e (dualNumberTangentEquiv (A, C)) fun i ↦ inl (ψ i : B) + inr (ψ' i) :=
      (hasOperSymbol_dualNumberTangentEquiv_iff e).mpr ⟨by simpa using hψ, by simpa using hC⟩
    exact h.isOper_iff.mpr fun i ↦ isUnit_iff_isUnit_fst.mpr (by simp)

end DualNumber

section Fibre

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {B : Type*} [CommRing B] [Algebra R B] (D : Derivation R B B)
  {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} {ψ : b.support → B}

/-- The tangent vectors over `B`, that is, `𝔤 ⊗ B`. -/
local notation "𝔤" => Derivation R H (Bialgebra.CounitAlgebra R H B)

/-- The Lie algebra `𝔟 ⊗ B` of the dynamic parabolic subgroup of `2ρ^∨`, as an `R`-module: the
adjoint connection is not linear over `B`. -/
local notation "𝔟" => Submodule.restrictScalars R (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := B) (Cocharacter.parabolicDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

/-- The Lie algebra `𝔫 ⊗ B` of the dynamic unipotent subgroup of `2ρ^∨`, as an `R`-module. -/
local notation "𝔫" => Submodule.restrictScalars R (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := B) (BialgHom.unipotentDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

/-- **The infinitesimal gauge action and the symbol.** Let `A` have symbol `ψ`. The point `1 + ε x`
carries `A + ε C` to a connection over `B[ε]` with the constant symbol `ψ` exactly when
`C - ∇_ad x ∈ 𝔟 ⊗ B`. -/
theorem HasOperSymbol.hasOperSymbol_pointGauge_dualNumberPoint_iff (h : HasOperSymbol e A ψ)
    {C x : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    HasOperSymbol e (D.mapCoeffsToDualNumber.pointGauge x.dualNumberPoint
        (dualNumberTangentEquiv (A, C))) (fun i ↦ inl (ψ i)) ↔
      C - D.adConnection A x ∈ 𝔟 := by
  rw [pointGauge_dualNumberPoint_dualNumberTangentEquiv,
    hasOperSymbol_dualNumberTangentEquiv_inl_iff, and_iff_right h,
    Submodule.restrictScalars_mem, LieSubalgebra.mem_toSubmodule]

variable (hodd : ∀ χ : Multiplicative M,
  DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
    Derivation.adjointWeightSpace π χ = ⊥)
include hodd

/-- **The adjoint connection of an oper maps `𝔫 ⊗ B` into `𝔟 ⊗ B`**, when no adjoint weight pairs
to `-1` with `2ρ^∨`. This is the infinitesimal form of the invariance of the symbol under `N`. -/
theorem HasOperSymbol.adConnection_mem_of_mem_unipotent (h : HasOperSymbol e A ψ) {x : 𝔤}
    (hx : x ∈ 𝔫) : D.adConnection A x ∈ 𝔟 := by
  have h0 : HasOperSymbol e (dualNumberTangentEquiv (A, 0)) fun i ↦ inl (ψ i) :=
    (hasOperSymbol_dualNumberTangentEquiv_inl_iff e).mpr ⟨h, zero_mem _⟩
  simpa using (h.hasOperSymbol_pointGauge_dualNumberPoint_iff D).mp
    (h0.pointGauge_of_mem_unipotent D.mapCoeffsToDualNumber hodd
      ((BialgHom.dualNumberPoint_mem_unipotent_iff _).mpr hx))

/-- The adjoint connection `∇_ad` of a connection with an oper symbol, as a map `𝔫 ⊗ B → 𝔟 ⊗ B`. Its
cokernel classifies the first-order deformations of `A` with constant symbol, modulo infinitesimal
gauge transformations by `N`; for the symbol `1` these are the deformations of a normalized
oper. -/
noncomputable def HasOperSymbol.unipotentAdConnection (h : HasOperSymbol e A ψ) : 𝔫 →ₗ[R] 𝔟 :=
  (D.adConnection A).restrict fun _ ↦ h.adConnection_mem_of_mem_unipotent D hodd

/-- The map `𝔫 ⊗ B → 𝔟 ⊗ B` sends `x` to `∇_ad x`. -/
@[simp]
theorem HasOperSymbol.coe_unipotentAdConnection_apply (h : HasOperSymbol e A ψ) (x : 𝔫) :
    (h.unipotentAdConnection D hodd x : 𝔤) = D.adConnection A x :=
  (rfl)

/-- The map `𝔫 ⊗ B → 𝔟 ⊗ B` depends only on `A`. -/
theorem HasOperSymbol.unipotentAdConnection_congr (h : HasOperSymbol e A ψ) {A' : 𝔤}
    {ψ' : b.support → B} (h' : HasOperSymbol e A' ψ') (hA : A = A') :
    h.unipotentAdConnection D hodd = h'.unipotentAdConnection D hodd :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [coe_unipotentAdConnection_apply, coe_unipotentAdConnection_apply, hA]

/-- The map `(𝔤/𝔫) ⊗ B → (𝔤/𝔟) ⊗ B` induced by the adjoint connection `∇_ad` of a connection with an
oper symbol. Its kernel is the algebroid fibre at `A`: it classifies the first-order gauge
transformations from the constant deformation of `A` to connections with the same constant symbol,
modulo infinitesimal ones by `N`. -/
noncomputable def HasOperSymbol.quotientAdConnection (h : HasOperSymbol e A ψ) :
    𝔤 ⧸ 𝔫 →ₗ[R] 𝔤 ⧸ 𝔟 :=
  (𝔫).mapQ 𝔟 (D.adConnection A) fun _ ↦ h.adConnection_mem_of_mem_unipotent D hodd

/-- The map `(𝔤/𝔫) ⊗ B → (𝔤/𝔟) ⊗ B` sends the class of `x` to the class of `∇_ad x`. -/
@[simp]
theorem HasOperSymbol.quotientAdConnection_mk (h : HasOperSymbol e A ψ) (x : 𝔤) :
    h.quotientAdConnection D hodd (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.adConnection A x) :=
  (rfl)

/-- The class of `x` lies in the algebroid fibre exactly when `∇_ad x ∈ 𝔟 ⊗ B`. -/
theorem HasOperSymbol.mk_mem_ker_quotientAdConnection_iff (h : HasOperSymbol e A ψ) {x : 𝔤} :
    Submodule.Quotient.mk x ∈ LinearMap.ker (h.quotientAdConnection D hodd) ↔
      D.adConnection A x ∈ 𝔟 := by
  rw [LinearMap.mem_ker, quotientAdConnection_mk, Submodule.Quotient.mk_eq_zero]

/-- **The anchor of the algebroid fibre of an oper**: the map from the kernel of
`∇_ad : (𝔤/𝔫) ⊗ B → (𝔤/𝔟) ⊗ B` to the cokernel of `∇_ad : 𝔫 ⊗ B → 𝔟 ⊗ B` that sends the class of
`x` to the class of `-∇_ad x = [x, A] - x′`. It is minus the connecting map of the snake lemma. -/
noncomputable def HasOperSymbol.operAnchor (h : HasOperSymbol e A ψ) :
    LinearMap.ker (h.quotientAdConnection D hodd) →ₗ[R]
      𝔟 ⧸ LinearMap.range (h.unipotentAdConnection D hodd) :=
  -Submodule.mapQConnecting fun _ ↦ h.adConnection_mem_of_mem_unipotent D hodd

/-! The next proofs unfold `operAnchor`, `unipotentAdConnection` and `quotientAdConnection`: the
general statements about `Submodule.mapQConnecting` are about the induced maps `LinearMap.restrict`
and `Submodule.mapQ`, which these definitions name. -/

/-- The anchor sends the class of `x`, which has `∇_ad x ∈ 𝔟 ⊗ B`, to the class of `-∇_ad x`. -/
@[simp]
theorem HasOperSymbol.operAnchor_mk (h : HasOperSymbol e A ψ) {x : 𝔤}
    (hx : Submodule.Quotient.mk x ∈ LinearMap.ker (h.quotientAdConnection D hodd)) :
    h.operAnchor D hodd ⟨Submodule.Quotient.mk x, hx⟩ =
      Submodule.Quotient.mk
        (-⟨D.adConnection A x, (h.mk_mem_ker_quotientAdConnection_iff D hodd).mp hx⟩) :=
  congrArg Neg.neg (Submodule.mapQConnecting_mk _ hx)

/-- The projection `ker ∇_ad → ker (∇_ad : (𝔤/𝔫) ⊗ B → (𝔤/𝔟) ⊗ B)`: an infinitesimal automorphism
of the connection gives an element of the algebroid fibre. -/
noncomputable def HasOperSymbol.isotropyMap (h : HasOperSymbol e A ψ) :
    LinearMap.ker (D.adConnection A) →ₗ[R] LinearMap.ker (h.quotientAdConnection D hodd) :=
  (𝔫).mkQ.restrict fun x hx ↦ (h.mk_mem_ker_quotientAdConnection_iff D hodd).mpr <| by
    rw [LinearMap.mem_ker.mp hx]
    exact zero_mem _

/-- The projection sends a horizontal section to its class. -/
@[simp]
theorem HasOperSymbol.coe_isotropyMap_apply (h : HasOperSymbol e A ψ)
    (x : LinearMap.ker (D.adConnection A)) :
    (h.isotropyMap D hodd x : 𝔤 ⧸ 𝔫) = Submodule.Quotient.mk x.val :=
  (rfl)

/-- The map from the cokernel of `∇_ad : 𝔫 ⊗ B → 𝔟 ⊗ B` to the cokernel of `∇_ad` on `𝔤 ⊗ B`,
induced by the inclusion of `𝔟`: it forgets the oper structure of a first-order deformation. -/
noncomputable def HasOperSymbol.cokerForget (h : HasOperSymbol e A ψ) :
    (𝔟 ⧸ LinearMap.range (h.unipotentAdConnection D hodd)) →ₗ[R]
      𝔤 ⧸ LinearMap.range (D.adConnection A) :=
  Submodule.mapQ _ _ (𝔟).subtype <|
    LinearMap.range_le_comap_range_of_comp_eq (f := (𝔫).subtype) <|
      LinearMap.ext (h.coe_unipotentAdConnection_apply D hodd)

/-- The map of cokernels sends the class of `C ∈ 𝔟 ⊗ B` to the class of `C`. -/
@[simp]
theorem HasOperSymbol.cokerForget_mk (h : HasOperSymbol e A ψ) (C : 𝔟) :
    h.cokerForget D hodd (Submodule.Quotient.mk C) = Submodule.Quotient.mk C.val :=
  (rfl)

/-- **The kernel of the anchor** consists of the classes of the horizontal sections of `∇_ad`, the
infinitesimal automorphisms of the connection. -/
theorem HasOperSymbol.exact_isotropyMap_operAnchor (h : HasOperSymbol e A ψ) :
    Function.Exact (h.isotropyMap D hodd) (h.operAnchor D hodd) := fun y ↦
  neg_eq_zero.trans (Submodule.exact_restrict_mkQ_mapQConnecting _ y)

/-- **The image of the anchor** consists of the classes that become trivial in the cokernel of
`∇_ad` on `𝔤 ⊗ B`: the deformations of the oper that do not deform the connection. -/
theorem HasOperSymbol.exact_operAnchor_cokerForget (h : HasOperSymbol e A ψ) :
    Function.Exact (h.operAnchor D hodd) (h.cokerForget D hodd) := by
  refine LinearMap.exact_iff.mpr (.trans ?_ (LinearMap.range_neg _).symm)
  exact (Submodule.exact_mapQConnecting_mapQ_subtype _).linearMap_ker_eq

/-- **The anchor is surjective exactly when `𝔟 ⊗ B` lies in the image of the adjoint connection**
on `𝔤 ⊗ B`. In that case the deformations of the oper with constant symbol, modulo infinitesimal
gauge transformations by `N`, do not deform the connection. -/
theorem HasOperSymbol.operAnchor_surjective_iff (h : HasOperSymbol e A ψ) :
    Function.Surjective (h.operAnchor D hodd) ↔ 𝔟 ≤ LinearMap.range (D.adConnection A) := by
  simp only [Function.Surjective, ← Set.mem_range, ← (h.exact_operAnchor_cokerForget D hodd _).eq,
    (Submodule.Quotient.mk_surjective _).forall, cokerForget_mk, Submodule.Quotient.mk_eq_zero,
    Subtype.forall, IsMemLE.le_iff_mem_imp_mem]

end Fibre

section BaseChange

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {B : Type*} [CommRing B] [Algebra R B] (D : Derivation R B B)
  {C : Type*} [CommRing C] [Algebra R C] {D' : Derivation R C C}
  {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} {ψ : b.support → B}
  (hodd : ∀ χ : Multiplicative M,
    DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
      Derivation.adjointWeightSpace π χ = ⊥)
  (φ : B →ₐ[R] C) (hφ : ∀ x, D' (φ x) = φ (D x))

/-- The Lie algebra `𝔟 ⊗ E`, as an `R`-module, for a commutative `R`-algebra `E`. -/
local notation "𝔟[" E "]" => Submodule.restrictScalars R (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := E) (Cocharacter.parabolicDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

/-- The Lie algebra `𝔫 ⊗ E`, as an `R`-module, for a commutative `R`-algebra `E`. -/
local notation "𝔫[" E "]" => Submodule.restrictScalars R (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := E) (BialgHom.unipotentDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

/-- **Base change of algebroid fibres** along an algebra map `φ : B → C` intertwining the
derivations: the class of `x` goes to the class of `φ ∘ x`. -/
noncomputable def HasOperSymbol.algebroidMap (h : HasOperSymbol e A ψ) :
    LinearMap.ker (h.quotientAdConnection D hodd) →ₗ[R]
      LinearMap.ker ((h.mapValue φ).quotientAdConnection D' hodd) :=
  ((𝔫[B]).mapQ 𝔫[C] (Derivation.mapValue φ) fun _ ↦
    HopfIdeal.mapValue_mem_lieSubalgebra _ φ).restrict fun y hy ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine ((h.mapValue φ).mk_mem_ker_quotientAdConnection_iff D' hodd).mpr ?_
      rw [← D.mapValue_adConnection φ D' hφ]
      exact HopfIdeal.mapValue_mem_lieSubalgebra _ φ
        ((h.mk_mem_ker_quotientAdConnection_iff D hodd).mp hy)

/-- Base change sends the class of `x` to the class of `φ ∘ x`. -/
@[simp]
theorem HasOperSymbol.coe_algebroidMap_mk (h : HasOperSymbol e A ψ)
    {x : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hx : Submodule.Quotient.mk x ∈ LinearMap.ker (h.quotientAdConnection D hodd)) :
    (h.algebroidMap D hodd φ hφ ⟨Submodule.Quotient.mk x, hx⟩ :
        Derivation R H (Bialgebra.CounitAlgebra R H C) ⧸ 𝔫[C]) =
      Submodule.Quotient.mk (Derivation.mapValue φ x) :=
  (rfl)

/-- Base change sends the class of `x` to the class of `φ ∘ x`, as elements of the algebroid
fibres. -/
theorem HasOperSymbol.algebroidMap_mk (h : HasOperSymbol e A ψ)
    {x : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hx : Submodule.Quotient.mk x ∈ LinearMap.ker (h.quotientAdConnection D hodd)) :
    h.algebroidMap D hodd φ hφ ⟨Submodule.Quotient.mk x, hx⟩ =
      ⟨Submodule.Quotient.mk (Derivation.mapValue φ x),
        h.coe_algebroidMap_mk D hodd φ hφ hx ▸ Subtype.property _⟩ :=
  Subtype.ext (h.coe_algebroidMap_mk D hodd φ hφ hx)

/-- Base change along the identity does not change the class of an element of the algebroid
fibre. -/
theorem HasOperSymbol.coe_algebroidMap_id (h : HasOperSymbol e A ψ)
    (y : LinearMap.ker (h.quotientAdConnection D hodd)) :
    (h.algebroidMap D (D' := D) hodd (AlgHom.id R B) (fun _ ↦ by simp) y :
        Derivation R H (Bialgebra.CounitAlgebra R H B) ⧸ 𝔫[B]) = y := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [coe_algebroidMap_mk, Derivation.mapValue_id, LinearMap.id_apply]

/-- Base change of algebroid fibres along a composite is the composite of the base changes. -/
theorem HasOperSymbol.coe_algebroidMap_comp (h : HasOperSymbol e A ψ)
    {E : Type*} [CommRing E] [Algebra R E] {D'' : Derivation R E E} (φ' : C →ₐ[R] E)
    (hφ' : ∀ x, D'' (φ' x) = φ' (D' x)) (hφ'' : ∀ x, D'' (φ'.comp φ x) = φ'.comp φ (D x))
    (y : LinearMap.ker (h.quotientAdConnection D hodd)) :
    (h.algebroidMap D hodd (φ'.comp φ) hφ'' y :
        Derivation R H (Bialgebra.CounitAlgebra R H E) ⧸ 𝔫[E]) =
      (h.mapValue φ).algebroidMap D' hodd φ' hφ' (h.algebroidMap D hodd φ hφ y) := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [coe_algebroidMap_mk, algebroidMap_mk, coe_algebroidMap_mk, Derivation.mapValue_mapValue]

/-- **The projection from horizontal sections commutes with base change**: the infinitesimal
automorphisms of the connection over `B` go to those over `C`. -/
@[simp]
theorem HasOperSymbol.algebroidMap_isotropyMap (h : HasOperSymbol e A ψ)
    (x : LinearMap.ker (D.adConnection A)) :
    h.algebroidMap D hodd φ hφ (h.isotropyMap D hodd x) =
      (h.mapValue φ).isotropyMap D' hodd ⟨Derivation.mapValue φ x.val, by
        rw [LinearMap.mem_ker, ← D.mapValue_adConnection φ D' hφ, LinearMap.mem_ker.mp x.property,
          map_zero]⟩ :=
  Subtype.ext <| h.coe_algebroidMap_mk D hodd φ hφ (h.isotropyMap D hodd x).property

include hφ in
/-- The adjoint connections `𝔫 ⊗ B → 𝔟 ⊗ B` and `𝔫 ⊗ C → 𝔟 ⊗ C` commute with base change. -/
private theorem HasOperSymbol.restrict_comp_unipotentAdConnection (h : HasOperSymbol e A ψ) :
    (Derivation.mapValue φ).restrict (p := 𝔟[B]) (q := 𝔟[C])
          (fun _ hd ↦ (Submodule.restrictScalars_mem R _ _).mpr
            (HopfIdeal.mapValue_mem_lieSubalgebra _ φ hd)) ∘ₗ
        h.unipotentAdConnection D hodd =
      (h.mapValue φ).unipotentAdConnection D' hodd ∘ₗ
        (Derivation.mapValue φ).restrict (p := 𝔫[B]) (q := 𝔫[C])
          (fun _ hd ↦ (Submodule.restrictScalars_mem R _ _).mpr
            (HopfIdeal.mapValue_mem_lieSubalgebra _ φ hd)) := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_restrict_apply, coe_unipotentAdConnection_apply,
    D.mapValue_adConnection φ D' hφ]

/-- **Base change of first-order deformations** with constant symbol, modulo infinitesimal gauge
transformations by `N`, along an algebra map `φ : B → C` intertwining the derivations: the class of
`C₁ ∈ 𝔟 ⊗ B` goes to that of `φ ∘ C₁`. -/
noncomputable def HasOperSymbol.deformationMap (h : HasOperSymbol e A ψ) :
    (𝔟[B] ⧸ LinearMap.range (h.unipotentAdConnection D hodd)) →ₗ[R]
      𝔟[C] ⧸ LinearMap.range ((h.mapValue φ).unipotentAdConnection D' hodd) :=
  Submodule.mapQ _ _
    ((Derivation.mapValue φ).restrict (p := 𝔟[B]) (q := 𝔟[C])
      fun _ hd ↦ (Submodule.restrictScalars_mem R _ _).mpr
        (HopfIdeal.mapValue_mem_lieSubalgebra _ φ hd)) <|
      LinearMap.range_le_comap_range_of_comp_eq (h.restrict_comp_unipotentAdConnection D hodd φ hφ)

/-- Base change sends the class of `v ∈ 𝔟 ⊗ B` to the class of `φ ∘ v`. -/
@[simp]
theorem HasOperSymbol.deformationMap_mk (h : HasOperSymbol e A ψ) (v : 𝔟[B]) :
    h.deformationMap D hodd φ hφ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk
        ⟨Derivation.mapValue φ v, HopfIdeal.mapValue_mem_lieSubalgebra _ φ v.property⟩ :=
  (rfl)

/-- Base change of deformations along the identity is the identity, up to the equality of the
cokernels for `A` and for its base change along the identity. -/
theorem HasOperSymbol.deformationMap_id (h : HasOperSymbol e A ψ)
    (y : 𝔟[B] ⧸ LinearMap.range (h.unipotentAdConnection D hodd)) :
    h.deformationMap D (D' := D) hodd (AlgHom.id R B) (fun _ ↦ by simp) y =
      Submodule.quotEquivOfEq _ _
        (congrArg LinearMap.range <| h.unipotentAdConnection_congr D hodd _ <| by
          rw [Derivation.mapValue_id, LinearMap.id_apply]) y := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [deformationMap_mk, Submodule.quotEquivOfEq_mk]
  exact congrArg _ (Subtype.ext (LinearMap.congr_fun Derivation.mapValue_id v.val))

/-- Base change of deformations along a composite is the composite of the base changes, up to the
equality of the cokernels for the two ways to write the base change of `A`. -/
theorem HasOperSymbol.deformationMap_comp (h : HasOperSymbol e A ψ)
    {E : Type*} [CommRing E] [Algebra R E] {D'' : Derivation R E E} (φ' : C →ₐ[R] E)
    (hφ' : ∀ x, D'' (φ' x) = φ' (D' x)) (hφ'' : ∀ x, D'' (φ'.comp φ x) = φ'.comp φ (D x))
    (y : 𝔟[B] ⧸ LinearMap.range (h.unipotentAdConnection D hodd)) :
    h.deformationMap D hodd (φ'.comp φ) hφ'' y =
      Submodule.quotEquivOfEq _ _
        (congrArg LinearMap.range <| ((h.mapValue φ).mapValue φ').unipotentAdConnection_congr D''
          hodd _ (Derivation.mapValue_mapValue φ' φ A))
        ((h.mapValue φ).deformationMap D' hodd φ' hφ' (h.deformationMap D hodd φ hφ y)) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [deformationMap_mk, deformationMap_mk, deformationMap_mk, Submodule.quotEquivOfEq_mk]
  exact congrArg _ (Subtype.ext (Derivation.mapValue_mapValue φ' φ v.val).symm)

/-- **Forgetting the oper structure commutes with base change** of first-order deformations. -/
theorem HasOperSymbol.cokerForget_deformationMap (h : HasOperSymbol e A ψ)
    (y : 𝔟[B] ⧸ LinearMap.range (h.unipotentAdConnection D hodd)) :
    (h.mapValue φ).cokerForget D' hodd (h.deformationMap D hodd φ hφ y) =
      Submodule.mapQ (LinearMap.range (D.adConnection A)) _ (Derivation.mapValue φ)
        (LinearMap.range_le_comap_range_of_comp_eq <|
          LinearMap.ext (D.mapValue_adConnection φ D' hφ A)) (h.cokerForget D hodd y) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [deformationMap_mk, cokerForget_mk, cokerForget_mk, Submodule.mapQ_apply]

/-- **The anchor commutes with base change.** -/
theorem HasOperSymbol.operAnchor_algebroidMap (h : HasOperSymbol e A ψ)
    (y : LinearMap.ker (h.quotientAdConnection D hodd)) :
    (h.mapValue φ).operAnchor D' hodd (h.algebroidMap D hodd φ hφ y) =
      h.deformationMap D hodd φ hφ (h.operAnchor D hodd y) := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [algebroidMap_mk, operAnchor_mk, operAnchor_mk, deformationMap_mk]
  refine congrArg _ (Subtype.ext ?_)
  simp [D.mapValue_adConnection φ D' hφ]

variable {φ}

/-- Base change of algebroid fibres along an injective algebra map is injective. -/
theorem HasOperSymbol.algebroidMap_injective (h : HasOperSymbol e A ψ)
    (hinj : Function.Injective φ) : Function.Injective (h.algebroidMap D hodd φ hφ) :=
  LinearMap.injective_restrict ((Submodule.mapQ_injective_iff _ _ _ _).mpr fun _ ↦
    (HopfIdeal.mapValue_mem_lieSubalgebra_iff _ hinj).mp) _

/-- **Injectivity on deformations.** Let `φ : B → C` be injective, and suppose that `x ∈ 𝔫 ⊗ C`
comes from `B` whenever `∇_ad x` does. Then base change along `φ` of first-order deformations of the
oper, with constant symbol and modulo infinitesimal gauge transformations by `N`, is injective. -/
theorem HasOperSymbol.deformationMap_injective (h : HasOperSymbol e A ψ)
    (hinj : Function.Injective φ)
    (hreg : ∀ x ∈ 𝔫[C],
      D'.adConnection (Derivation.mapValue φ A) x ∈ LinearMap.range (Derivation.mapValue φ) →
        x ∈ LinearMap.range (Derivation.mapValue φ)) :
    Function.Injective (h.deformationMap D hodd φ hφ) := by
  refine LinearMap.injective_mapQ_of_regular (h.restrict_comp_unipotentAdConnection D hodd φ hφ)
    (LinearMap.injective_restrict (mapValue_injective hinj) _) ?_
  rintro ⟨n, hn⟩ ⟨v, hv⟩
  rw [Subtype.ext_iff, LinearMap.coe_restrict_apply, coe_unipotentAdConnection_apply] at hv
  obtain ⟨m, rfl⟩ := hreg n hn ⟨v, hv⟩
  exact ⟨⟨m, (HopfIdeal.mapValue_mem_lieSubalgebra_iff _ hinj).mp hn⟩,
    Subtype.ext (LinearMap.coe_restrict_apply _ _)⟩

/-- **The algebroid fibre over `B` is a fibre product.** Let `φ : B → C` be injective, and suppose
that a tangent vector `x` over `C` with `∇_ad x ∈ 𝔟 ⊗ C` comes from `B` whenever `∇_ad x` does. Then
an element of the algebroid fibre over `C` at the base change of an oper comes from `B` exactly when
its anchor does. -/
theorem HasOperSymbol.mem_range_algebroidMap_iff (h : HasOperSymbol e A ψ)
    (hinj : Function.Injective φ)
    (hreg : ∀ x, D'.adConnection (Derivation.mapValue φ A) x ∈ 𝔟[C] →
      D'.adConnection (Derivation.mapValue φ A) x ∈ LinearMap.range (Derivation.mapValue φ) →
        x ∈ LinearMap.range (Derivation.mapValue φ))
    {y : LinearMap.ker ((h.mapValue φ).quotientAdConnection D' hodd)} :
    y ∈ LinearMap.range (h.algebroidMap D hodd φ hφ) ↔
      (h.mapValue φ).operAnchor D' hodd y ∈ LinearMap.range (h.deformationMap D hodd φ hφ) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (h.operAnchor_algebroidMap D hodd φ hφ y).symm⟩
  · rintro ⟨v, hv⟩
    obtain ⟨y, hy⟩ := y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [deformationMap_mk, operAnchor_mk, Submodule.Quotient.eq] at hv
    obtain ⟨⟨n, hn⟩, hnv⟩ := hv
    -- `n - x` has the same class as `-x`, and `∇_ad (n - x) = φ ∘ v`.
    replace hnv : D'.adConnection (Derivation.mapValue φ A) (n - x) = Derivation.mapValue φ v := by
      rw [map_sub, sub_eq_iff_eq_add]
      simpa only [coe_unipotentAdConnection_apply, sub_neg_eq_add, Submodule.coe_add]
        using congrArg Subtype.val hnv
    obtain ⟨m, hm⟩ := hreg (n - x)
      (hnv ▸ HopfIdeal.mapValue_mem_lieSubalgebra _ φ v.property) ⟨v, hnv.symm⟩
    have hm' : D.adConnection A m = v := mapValue_injective hinj <| by
      rw [D.mapValue_adConnection φ D' hφ, hm, hnv]
    refine ⟨⟨Submodule.Quotient.mk (-m), (h.mk_mem_ker_quotientAdConnection_iff D hodd).mpr ?_⟩,
      Subtype.ext ?_⟩
    · rw [map_neg, hm']
      exact neg_mem v.property
    · rw [coe_algebroidMap_mk, Submodule.Quotient.eq, map_neg, hm]
      simpa using hn

end BaseChange

section Principal

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra k B] (D : Derivation k B B)
  {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}

local notation "𝔟" => Submodule.restrictScalars k (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := B) (Cocharacter.parabolicDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

local notation "𝔫" => Submodule.restrictScalars k (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := B) (BialgHom.unipotentDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

variable {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
include t

/-- **Opers are transversal to the gauge orbits**: `𝔤 ⊗ B = 𝔟 ⊗ B + ∇_ad (𝔤 ⊗ B)` for the adjoint
connection `∇_ad` of an oper, when `∑ᵢ fᵢ` belongs to an `sl₂`-triple whose neutral element is the
differential of `2ρ^∨`. -/
theorem _root_.IsSl2Triple.sup_range_adConnection_eq_top (hA : IsOper e A) :
    𝔟 ⊔ LinearMap.range (D.adConnection A) = ⊤ := by
  obtain ⟨M, -, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := k)
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  obtain ⟨u, rfl⟩ := (tangentScalarExtensionEquiv (R := k) (A := H) (B := B)).surjective x
  -- Solve `u + [y, A] - y′ ∈ 𝔟 ⊗ B` by going up the weight filtration.
  obtain ⟨y, -, hy⟩ := exists_mem_smul_top_add_lie_sub_mem_baseChange_layer_zero hM D (J := ⊤)
    (fun _ _ ↦ Submodule.mem_top) (fun i hi x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := t.exists_mem_layer_add_lie_mem_of_isOper hA hi hx
      exact ⟨y, Submodule.baseChange_mono B (LieFiltration.antitone _ (by omega)) hy, hxy⟩)
    (u := u) (by simp)
  rw [← BialgHom.weightFiltration_dual_cotangentSpace_eq_ofEigenspaceAd_layer,
    ← BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff] at hy
  refine Submodule.mem_sup.mpr ⟨_, hy, _, ⟨tangentScalarExtensionEquiv y, rfl⟩, ?_⟩
  have hlie : tangentScalarExtensionEquiv ⁅y, tangentScalarExtensionEquiv.symm A⁆ =
      ⁅tangentScalarExtensionEquiv y, A⁆ := by simp
  rw [map_add, map_sub, hlie, tangentScalarExtensionEquiv_ofDerivation, adConnection_apply,
    ← lie_skew A]
  abel

/-- **Up to gauge equivalence, every first-order deformation of the connection of an oper comes from
a deformation of the oper with constant symbol**, for an `sl₂`-triple as above: the cokernel of
`∇_ad : 𝔫 ⊗ B → 𝔟 ⊗ B` maps onto that of `∇_ad` on `𝔤 ⊗ B`. -/
theorem _root_.IsSl2Triple.cokerForget_surjective {ψ : b.support → Bˣ}
    (h : HasOperSymbol e A fun i ↦ ψ i) (hodd : ∀ χ : Multiplicative M,
      DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
        Derivation.adjointWeightSpace π χ = ⊥) :
    Function.Surjective (h.cokerForget D hodd) := by
  refine Submodule.Quotient.mk_surjective _ |>.forall.mpr fun x ↦ ?_
  obtain ⟨C, hC, y, hy, rfl⟩ := Submodule.mem_sup.mp
    ((t.sup_range_adConnection_eq_top D h.isOper).ge (Submodule.mem_top (x := x)))
  exact ⟨Submodule.Quotient.mk ⟨C, hC⟩, by simpa [Submodule.Quotient.eq] using hy⟩

/-- **Opers have no infinitesimal automorphisms in `𝔫 ⊗ B`**: no nonzero `x ∈ 𝔫 ⊗ B` is horizontal
for the adjoint connection of an oper, for an `sl₂`-triple as above. -/
theorem _root_.IsSl2Triple.disjoint_ker_adConnection (hA : IsOper e A) :
    Disjoint 𝔫 (LinearMap.ker (D.adConnection A)) := by
  refine Submodule.disjoint_def.mpr fun x hx hxA ↦ ?_
  obtain ⟨-, n, -, hn⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := k)
  obtain ⟨y, rfl⟩ := (tangentScalarExtensionEquiv (R := k) (A := H) (B := B)).surjective x
  have hyA : ⁅y, tangentScalarExtensionEquiv.symm A⁆ = Lie.Derivation.ofDerivation _ D y := by
    refine tangentScalarExtensionEquiv.injective ?_
    rw [LinearMap.mem_ker, adConnection_apply, ← lie_skew, add_neg_eq_zero] at hxA
    rw [tangentScalarExtensionEquiv_ofDerivation, hxA]
    simp
  -- `⁅y, A⁆ = y′` has at least the weight of `y`, so the weight of `y` can be raised.
  have key (m : ℕ) : y ∈ ((LieFiltration.ofEigenspaceAd k
      ((cotangentDualLieEquiv (R := k) (H := H)).symm
        (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer
            (m + 1)).baseChange B := by
    induction m with
    | zero =>
      rw [← BialgHom.weightFiltration_dual_cotangentSpace_eq_ofEigenspaceAd_layer]
      simpa using
        (BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff
          _).mp hx
    | succ m ih =>
      push_cast
      refine t.mem_layer_add_one_of_lie_mem_of_isOper hA (by omega) ih ?_
      rw [hyA]
      exact Submodule.baseChange_mono B (LieFiltration.antitone _ (by omega))
        (Lie.Derivation.ofDerivation_mem_baseChange D ih)
  have hy := Submodule.baseChange_mono B
    (LieFiltration.antitone _ (by omega : n ≤ n.toNat + 1)) (key n.toNat)
  rw [hn, Submodule.baseChange_bot, Submodule.mem_bot] at hy
  rw [hy, map_zero]

/-- **The infinitesimal automorphisms of the connection of an oper embed into the algebroid fibre**,
for an `sl₂`-triple as above. -/
theorem _root_.IsSl2Triple.isotropyMap_injective {ψ : b.support → Bˣ}
    (h : HasOperSymbol e A fun i ↦ ψ i) (hodd : ∀ χ : Multiplicative M,
      DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
        Derivation.adjointWeightSpace π χ = ⊥) :
    Function.Injective (h.isotropyMap D hodd) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext ?_
  rw [Subtype.ext_iff, HasOperSymbol.coe_isotropyMap_apply, ZeroMemClass.coe_zero,
    Submodule.Quotient.mk_eq_zero] at hx
  exact Submodule.disjoint_def.mp (t.disjoint_ker_adConnection D h.isOper) _ hx x.property

end Principal

end Derivation
