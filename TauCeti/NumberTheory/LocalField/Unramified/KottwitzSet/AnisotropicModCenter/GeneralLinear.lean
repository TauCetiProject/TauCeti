/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Regular
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.LocalField
import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.WeilRestriction
import TauCeti.NumberTheory.LocalField.Unramified.Completion.Tower
import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.AnisotropicModCenter.Basic
import TauCeti.RingTheory.Norm.Units

/-!
# Basic classes of `GL_n` and the multiplicative group of a field extension

Let `K/E` be a finite extension of nonarchimedean local fields of degree `n`, which may be ramified
or inseparable. A basis of `K` over `E` gives a homomorphism from `T = Res_{K/E} 𝔾ₘ` to `GL_n`, the
regular representation (`TauCeti.Algebra.WeilRestriction.multiplicativeGroupComodule`). This file
proves that the image of `B(T) → B(GL_n)` is exactly the set of basic classes.

The image consists of basic classes because `T → GL_n` is anisotropic modulo the center. For the
other inclusion, a basic class of `GL_n` is determined by its Kottwitz invariant, the order of the
determinant. The determinant of a point `t` of `T` over `Breve E` is the norm of the corresponding
unit of `Breve E ⊗[E] K`, and some such norm is a uniformizer. If `K₀` is the maximal unramified
subextension of `K/E`, embedded into `Breve E`, this norm comes from the norm to `K₀` of a
uniformizer of `K`.

For a tuple `μ` of integers, it follows that the class of `t` maps to the basic element of
`B(GL_n, {μ})` exactly when the order of the norm of `t` is `∑ i, μ i`, and that this basic element
always lies in the image.

The formula for the Kottwitz invariant holds for `Res_{B/E} 𝔾ₘ` with any finite commutative
`E`-algebra `B`, and the image consists of basic classes if `0` and `1` are the only idempotents of
`B`.

## Main results

All names are in the namespace `TauCeti.MaxUnramifiedCompletion.KottwitzSet`.

* `kottwitzInvariant_mapDomain_multiplicativeGroupComodule`: the Kottwitz invariant of the image of
  the class of `t` is the order of the norm of `t`.
* `isBasic_mapDomain_multiplicativeGroupComodule`: the image of `B(T)` consists of basic classes.
* `range_mapDomain_multiplicativeGroupComodule`: the image of `B(T)` is the set of basic classes.
* `mapDomain_multiplicativeGroupComodule_mem_acceptableClasses_iff` and
  `exists_mapDomain_multiplicativeGroupComodule_mem_acceptableClasses`: the image of `B(T)` and the
  sets `B(GL_n, {μ})`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985),
  Proposition 5.3.
* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Lemma 1.1.8.
-/

public section

open ValuativeRel WithConv TauCeti.Algebra
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.MaxUnramifiedCompletion.KottwitzSet

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ}

/-- **The Kottwitz invariant of a class from `Res_{B/E} 𝔾ₘ`.** The image in `B(GL_n)` of the class
of a point `t` of `Res_{B/E} 𝔾ₘ` over `Breve E` has as Kottwitz invariant the order of the norm of
the unit of `Breve E ⊗[E] B` attached to `t`. -/
theorem kottwitzInvariant_mapDomain_multiplicativeGroupComodule {B : Type*} [CommRing B]
    [Algebra E B] [Module.Finite E B] (b : Module.Basis (Fin n) E B)
    (t : WithConv (WeilRestriction E B B[T;T⁻¹] →ₐ[E] Breve E)) :
    letI := WeilRestriction.multiplicativeGroupComodule E B
    kottwitzInvariant E (Fin n) (GeneralLinear.twistedConjClassesEquiv n
      (frobenius E : Breve E →ₐ[E] Breve E) (AlgHom.TwistedConjClasses.mapDomain _
        (Comodule.coordinateBialgHom b) (.mk _ t : KottwitzSet E (WeilRestriction E B B[T;T⁻¹])))) =
      (valuation (Breve E)).discreteNormalization.ord (Algebra.norm (Breve E)
        ((Algebra.TensorProduct.comm E (Breve E) B).symm
          (WeilRestriction.multiplicativeGroupPoints E B (Breve E) t))) := by
  let _ := WeilRestriction.multiplicativeGroupComodule E B
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, kottwitzInvariant_twistedConjClassesEquiv_mk,
    WeilRestriction.det_pointsMulEquiv_multiplicativeGroupComodule]

section CommRing

variable {B : Type u} [CommRing B] [Algebra E B] [Module.Finite E B] (b : Module.Basis (Fin n) E B)

/-- **The image of `B(Res_{B/E} 𝔾ₘ)` in `B(GL_n)` consists of basic classes** if `0` and `1` are the
only idempotents of `B`, for instance if `B` is a field. -/
theorem isBasic_mapDomain_multiplicativeGroupComodule
    (hB : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1)
    (x : KottwitzSet E (WeilRestriction E B B[T;T⁻¹])) :
    letI := WeilRestriction.multiplicativeGroupComodule E B
    IsBasic (AlgHom.TwistedConjClasses.mapDomain _ (Comodule.coordinateBialgHom b) x :
      KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) := by
  let _ := WeilRestriction.multiplicativeGroupComodule E B
  exact forall_isBasic_mapDomain_iff_isAnisotropicModCenter.2
    (WeilRestriction.isAnisotropicModCenter_multiplicativeGroupComodule hB b) x

/-- **Acceptable classes from `Res_{B/E} 𝔾ₘ`.** Let `0` and `1` be the only idempotents of `B`. The
image in `B(GL_n)` of a class of `B(Res_{B/E} 𝔾ₘ)` lies in `B(GL_n, {μ})` if and only if its
Kottwitz invariant is `∑ i, μ i`. The image is basic, so it is then the unique basic element of
`B(GL_n, {μ})` (`existsUnique_isBasic_mem_acceptableClasses`). -/
theorem mapDomain_multiplicativeGroupComodule_mem_acceptableClasses_iff {π : 𝒪[E]}
    (hB : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) (hπ : Irreducible π) {μ : Fin n → ℤ}
    (x : KottwitzSet E (WeilRestriction E B B[T;T⁻¹])) :
    letI := WeilRestriction.multiplicativeGroupComodule E B
    GeneralLinear.twistedConjClassesEquiv n (frobenius E : Breve E →ₐ[E] Breve E)
        (AlgHom.TwistedConjClasses.mapDomain _ (Comodule.coordinateBialgHom b) x) ∈
        GeneralLinear.acceptableClasses _ (algebraMap E (Breve E) π) μ ↔
      kottwitzInvariant E (Fin n) (GeneralLinear.twistedConjClassesEquiv n
        (frobenius E : Breve E →ₐ[E] Breve E) (AlgHom.TwistedConjClasses.mapDomain _
          (Comodule.coordinateBialgHom b) x)) = ∑ i, μ i := by
  let _ := WeilRestriction.multiplicativeGroupComodule E B
  -- `kottwitzInvariant E` is defined for the coercion of `frobenius E` to a ring homomorphism, and
  -- the class here for the coercion through `E`-algebra homomorphisms. They agree by `rfl`
  -- (`AlgEquiv.toAlgHom_toRingHom`). One cannot rewrite with this equality here, since the type of
  -- the argument of `kottwitzInvariant E` contains the first coercion.
  exact ((isBasic_iff_isBasic_twistedConjClassesEquiv hπ _).1
    (isBasic_mapDomain_multiplicativeGroupComodule b hB x)).mem_acceptableClasses_iff
      (discreteNormalization_frobenius E) (discreteNormalization_algebraMap_of_irreducible hπ)

end CommRing

/-- **Every integer is the Kottwitz invariant of a class from `Res_{K/E} 𝔾ₘ`.** -/
theorem exists_kottwitzInvariant_mapDomain_multiplicativeGroupComodule_eq {K : Type*} [Field K]
    [Algebra E K] [Module.Finite E K] (b : Module.Basis (Fin n) E K) (m : ℤ) :
    letI := WeilRestriction.multiplicativeGroupComodule E K
    ∃ x : KottwitzSet E (WeilRestriction E K K[T;T⁻¹]),
      kottwitzInvariant E (Fin n) (GeneralLinear.twistedConjClassesEquiv n
        (frobenius E : Breve E →ₐ[E] Breve E) (AlgHom.TwistedConjClasses.mapDomain _
          (Comodule.coordinateBialgHom b) x)) = m := by
  obtain ⟨y, hy⟩ := exists_isUniformizer_norm_tensorProduct E K
  -- The point given by the unit `y ^ m` of `Breve E ⊗[E] K`, whose norm has order `m`.
  let u : (K ⊗[E] Breve E)ˣ :=
    Units.mapEquiv (Algebra.TensorProduct.comm E (Breve E) K).toMulEquiv (y ^ m)
  have hu : (Algebra.TensorProduct.comm E (Breve E) K).symm (u : K ⊗[E] Breve E) =
      ((y ^ m : (Breve E ⊗[E] K)ˣ) : Breve E ⊗[E] K) := by
    simp [u, -map_zpow]
  have hN : Algebra.norm (Breve E) ((y ^ m : (Breve E ⊗[E] K)ˣ) : Breve E ⊗[E] K) =
      Algebra.norm (Breve E) (y : Breve E ⊗[E] K) ^ m := by
    rw [← Algebra.coe_normUnits, map_zpow, Units.val_zpow_eq_zpow_val, Algebra.coe_normUnits]
  refine ⟨.mk _ ((WeilRestriction.multiplicativeGroupPoints E K (Breve E)).symm u), ?_⟩
  rw [kottwitzInvariant_mapDomain_multiplicativeGroupComodule, MulEquiv.apply_symm_apply, hu, hN,
    Valuation.ord_zpow, hy.ord_discreteNormalization, mul_one]

variable {K : Type u} [Field K] [Algebra E K] [Module.Finite E K] (b : Module.Basis (Fin n) E K)

/-- **The basic element of `B(GL_n, {μ})` comes from `Res_{K/E} 𝔾ₘ`**, for every tuple `μ` of
integers and every extension `K/E` of degree `n`. By `isBasic_mapDomain_multiplicativeGroupComodule`
the class in the statement is basic. -/
theorem exists_mapDomain_multiplicativeGroupComodule_mem_acceptableClasses {π : 𝒪[E]}
    (hπ : Irreducible π) (μ : Fin n → ℤ) :
    letI := WeilRestriction.multiplicativeGroupComodule E K
    ∃ x : KottwitzSet E (WeilRestriction E K K[T;T⁻¹]),
      GeneralLinear.twistedConjClassesEquiv n (frobenius E : Breve E →ₐ[E] Breve E)
        (AlgHom.TwistedConjClasses.mapDomain _ (Comodule.coordinateBialgHom b) x) ∈
        GeneralLinear.acceptableClasses _ (algebraMap E (Breve E) π) μ :=
  (exists_kottwitzInvariant_mapDomain_multiplicativeGroupComodule_eq b (∑ i, μ i)).imp fun x hx ↦
    (mapDomain_multiplicativeGroupComodule_mem_acceptableClasses_iff b
      (fun _ ↦ IsIdempotentElem.iff_eq_zero_or_one.1) hπ x).2 hx

/-- **The basic classes of `GL_n` are the classes from `Res_{K/E} 𝔾ₘ`.** Let `K/E` be a finite
extension of a nonarchimedean local field `E`, and let `b` be a basis with `n` elements. The image
of `B(Res_{K/E} 𝔾ₘ) → B(GL_n)` is the set of basic classes. The extension may be ramified or
inseparable. -/
theorem range_mapDomain_multiplicativeGroupComodule :
    letI := WeilRestriction.multiplicativeGroupComodule E K
    Set.range (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E)
      (Comodule.coordinateBialgHom (H := WeilRestriction E K K[T;T⁻¹]) b)) =
        {x : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n) | x.IsBasic} := by
  let _ := WeilRestriction.multiplicativeGroupComodule E K
  have hbasic := isBasic_mapDomain_multiplicativeGroupComodule b
    fun _ ↦ IsIdempotentElem.iff_eq_zero_or_one.1
  refine (Set.range_subset_iff.2 hbasic).antisymm fun x hx ↦ ?_
  have : NeZero n := ⟨fun h ↦ (Fin.pos_iff_nonempty.2 b.index_nonempty).ne' h⟩
  obtain ⟨y, hy⟩ := exists_kottwitzInvariant_mapDomain_multiplicativeGroupComodule_eq b _
  exact ⟨y, bijOn_kottwitzInvariant_isBasic_generalLinear.injOn (hbasic y) hx hy⟩

end TauCeti.MaxUnramifiedCompletion.KottwitzSet
