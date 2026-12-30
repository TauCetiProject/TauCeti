/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Product
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Divisibility
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Tower
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension

/-!
# Abelian varieties with complex multiplication

An abelian variety `A` of dimension `g` over a field `K` has *complex multiplication* when
its rational endomorphism algebra `End⁰(A) = ℚ ⊗ End(A)` contains a commutative semisimple
`ℚ`-subalgebra of dimension `2g` sharing its identity. This is a property of `A`: no such
subalgebra is chosen, and the definition makes sense in every characteristic. Having complex
multiplication *geometrically* means having it after extension to an algebraic closure.

## Main definitions

* `AbelianVariety.HasCM`: `End⁰(A)` contains a commutative semisimple `ℚ`-subalgebra of
  dimension `2 * dim A` with the same identity, given as the image of an injective unital
  `ℚ`-algebra map `E →ₐ[ℚ] End⁰(A)`.
* `AbelianVariety.HasGeometricCM`: `HasCM` of the base change of `A` to `AlgebraicClosure K`.

Both are characterised by `AbelianVariety.hasCM_iff` and `AbelianVariety.hasGeometricCM_iff`,
and `AbelianVariety.HasCM.intro` builds `HasCM` from an embedding. `HasGeometricCM` can be tested
over any algebraic closure of `K` (`AbelianVariety.hasGeometricCM_iff_of_isAlgClosure`).

## Main results

* `AbelianVariety.HasCM.of_injective`: an injective `ℚ`-algebra map of rational endomorphism
  algebras between abelian varieties of the same dimension transports `HasCM`, possibly over
  another field.
* `AbelianVariety.IsIsogeny.hasCM_iff`: `HasCM` is invariant under isogeny, which identifies the
  rational endomorphism algebras (`AbelianVariety.IsIsogeny.end0AlgEquiv`).
* `AbelianVariety.HasCM.baseChange`: `HasCM` is preserved by extension of the ground field, since
  `End⁰(A) → End⁰(A_L)` is injective (`AbelianVariety.tensorEndBaseChange_injective`) and extension
  of the field does not change the dimension. Hence `HasCM` implies `HasGeometricCM`
  (`AbelianVariety.HasCM.hasGeometricCM`).
* `HasGeometricCM` is invariant under isogeny (`AbelianVariety.IsIsogeny.hasGeometricCM_iff`), is
  preserved by every extension of the ground field (`AbelianVariety.HasGeometricCM.baseChange`) and
  descends along algebraic ones (`AbelianVariety.hasGeometricCM_baseChange_iff`).
* `AbelianVariety.HasCM.piObj`: a finite product of abelian varieties with complex
  multiplication has complex multiplication, through the block-diagonal embedding
  `AbelianVariety.tensorEndPiMap`; in particular so do a finite power and the product `A × B` of
  two (`AbelianVariety.HasCM.prod`). `HasGeometricCM` also passes to `A × B`
  (`AbelianVariety.HasGeometricCM.prod`).
* `AbelianVariety.hasCM_of_dim_eq_zero`: the zero-dimensional abelian variety has complex
  multiplication, since `End⁰(A)` is the zero ring.

## References

* J. S. Milne, *Complex multiplication*, Chapter I, Section 3.
* J. S. Milne, *Abelian Varieties* (2022), Section 12 (endomorphism algebras).
-/

public section

universe u v

open CategoryTheory Limits TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- An abelian variety `A` over a field **has complex multiplication** when its rational
endomorphism algebra `End⁰(A)` contains a commutative semisimple `ℚ`-subalgebra of dimension
`2 * dim A` with the same identity. It is phrased with an injective unital `ℚ`-algebra map
`φ : E →ₐ[ℚ] End⁰(A)` from an abstract commutative semisimple `ℚ`-algebra `E`, whose image is the
subalgebra. -/
def HasCM (A : AbelianVariety K) : Prop :=
  ∃ (E : Type) (_ : CommRing E) (_ : Algebra ℚ E) (φ : E →ₐ[ℚ] End0 A), Function.Injective φ ∧
    IsSemisimpleRing E ∧ FiniteDimensional ℚ E ∧ (Module.finrank ℚ E : WithBot ℕ∞) = 2 * A.dim

/-- An abelian variety over `K` **has geometric complex multiplication** when its base change to
an algebraic closure of `K` has complex multiplication. -/
def HasGeometricCM (A : AbelianVariety K) : Prop :=
  HasCM (A.baseChange (AlgebraicClosure K))

/-- `A` has complex multiplication exactly when some commutative semisimple `ℚ`-algebra of
dimension `2 * dim A` embeds unitally in `End⁰(A)`. -/
theorem hasCM_iff {A : AbelianVariety K} :
    HasCM A ↔ ∃ (E : Type) (_ : CommRing E) (_ : Algebra ℚ E) (φ : E →ₐ[ℚ] End0 A),
      Function.Injective φ ∧ IsSemisimpleRing E ∧ FiniteDimensional ℚ E ∧
        (Module.finrank ℚ E : WithBot ℕ∞) = 2 * A.dim :=
  Iff.rfl

/-- **The zero-dimensional abelian variety has complex multiplication**: its rational
endomorphism algebra is the zero ring, which is a commutative semisimple `ℚ`-algebra of
dimension `0 = 2 * 0`. -/
theorem hasCM_of_dim_eq_zero {A : AbelianVariety K} (hA : A.dim = 0) : HasCM A := by
  have := subsingleton_end0_of_dim_eq_zero hA
  refine ⟨PUnit, inferInstance, inferInstance, default, Function.injective_of_subsingleton _,
    inferInstance, inferInstance, ?_⟩
  rw [Module.finrank_zero_of_subsingleton, hA]
  simp

/-- A unital embedding of a commutative semisimple `ℚ`-algebra of dimension `2 * dim A` in
`End⁰(A)` shows that `A` has complex multiplication. The algebra may live in any universe, for
instance a subalgebra of `End⁰(A)` itself. Its finite-dimensionality is automatic: when its
`Module.finrank` is `0`, the abelian variety is zero-dimensional. -/
theorem HasCM.intro {A : AbelianVariety K} {E : Type*} [CommRing E] [Algebra ℚ E]
    [IsSemisimpleRing E] (φ : E →ₐ[ℚ] End0 A) (hφ : Function.Injective φ)
    (hrank : (Module.finrank ℚ E : WithBot ℕ∞) = 2 * A.dim) : HasCM A := by
  by_cases hA : A.dim = 0
  · exact hasCM_of_dim_eq_zero hA
  have : FiniteDimensional ℚ E := by
    refine Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h ↦ hA ?_)
    simpa [h, eq_comm] using hrank
  have : Small.{0} E := Module.Finite.small.{0} ℚ E
  let e := Shrink.algEquiv.{0} ℚ E
  exact ⟨Shrink.{0} E, _, _, φ.comp e.toAlgHom, hφ.comp e.injective,
    e.toRingEquiv.symm.isSemisimpleRing, e.toLinearEquiv.symm.finiteDimensional,
    e.toLinearEquiv.finrank_eq ▸ hrank⟩

/-- `A` has geometric complex multiplication exactly when its base change to `AlgebraicClosure K`
has complex multiplication. -/
theorem hasGeometricCM_iff {A : AbelianVariety K} :
    HasGeometricCM A ↔ HasCM (A.baseChange (AlgebraicClosure K)) :=
  Iff.rfl

/-- **Transport of complex multiplication along an injective algebra map.** If `End⁰(A)` maps
injectively into `End⁰(B)` by a `ℚ`-algebra map and `A` and `B` have the same dimension, then
`B` has complex multiplication when `A` does. The abelian varieties may live over different
fields. -/
theorem HasCM.of_injective {K' : Type*} [Field K'] {A : AbelianVariety K}
    {B : AbelianVariety K'} (hA : HasCM A) (ψ : End0 A →ₐ[ℚ] End0 B)
    (hψ : Function.Injective ψ) (hdim : A.dim = B.dim) : HasCM B := by
  obtain ⟨E, _, _, φ, hφ, hss, hfin, hrank⟩ := hA
  exact ⟨E, _, _, ψ.comp φ, hψ.comp hφ, hss, hfin, hdim ▸ hrank⟩

/-- Abelian varieties of the same dimension with isomorphic rational endomorphism algebras
either both have complex multiplication or neither does. -/
theorem hasCM_iff_of_algEquiv {K' : Type*} [Field K'] {A : AbelianVariety K}
    {B : AbelianVariety K'} (e : End0 A ≃ₐ[ℚ] End0 B) (hdim : A.dim = B.dim) :
    HasCM A ↔ HasCM B :=
  ⟨fun h ↦ h.of_injective e.toAlgHom (by exact e.injective) hdim,
    fun h ↦ h.of_injective e.symm.toAlgHom (by exact e.symm.injective) hdim.symm⟩

/-- **Complex multiplication is invariant under isogeny**: an isogeny becomes invertible with
rational coefficients, so it identifies the rational endomorphism algebras, and it preserves the
dimension. -/
theorem IsIsogeny.hasCM_iff {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f) :
    HasCM A ↔ HasCM B :=
  hasCM_iff_of_algEquiv hf.end0AlgEquiv hf.dim_eq

/-- **Complex multiplication is preserved by extension of the ground field**, since
`End⁰(A) → End⁰(A_L)` (`AbelianVariety.tensorEndBaseChange`) is an injective unital ring map and the
dimension does not change. -/
theorem HasCM.baseChange {A : AbelianVariety K} (hA : HasCM A) (L : Type u) [Field L]
    [Algebra K L] : HasCM (A.baseChange L) :=
  hA.of_injective (tensorEndBaseChange ℚ A L) (tensorEndBaseChange_injective ℚ L)
    (A.dim_baseChange L).symm

/-- **Complex multiplication over one extension passes to every extension it embeds in.** If `A`
has complex multiplication over `L` and `L` embeds in `M` over `K`, then `A` has complex
multiplication over `M`, since `A_M` is the base change of `A_L` along the embedding. -/
theorem HasCM.baseChange_of_algHom {A : AbelianVariety K} {L M : Type u} [Field L] [Algebra K L]
    [Field M] [Algebra K M] (h : HasCM (A.baseChange L)) (i : L →ₐ[K] M) :
    HasCM (A.baseChange M) := by
  let := i.toAlgebra
  have : IsScalarTower K L M := .of_algHom i
  exact (isIsogeny_of_isIso (A.baseChangeTowerIso L M).hom).hasCM_iff.mp (h.baseChange M)

/-- If `A` has geometric complex multiplication, then it has complex multiplication over every
algebraically closed extension of its ground field. -/
theorem HasGeometricCM.hasCM_baseChange {A : AbelianVariety K} (h : HasGeometricCM A)
    (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] : HasCM (A.baseChange L) :=
  (hasGeometricCM_iff.mp h).baseChange_of_algHom IsAlgClosed.lift

/-- **Geometric complex multiplication does not depend on the algebraic closure**: it can be
tested over any algebraic closure `L` of `K`. -/
theorem hasGeometricCM_iff_of_isAlgClosure (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] [IsAlgClosure K L] : HasGeometricCM A ↔ HasCM (A.baseChange L) :=
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  ⟨fun h ↦ h.hasCM_baseChange L, fun h ↦ hasGeometricCM_iff.mpr <|
    h.baseChange_of_algHom (IsAlgClosure.equiv K L (AlgebraicClosure K)).toAlgHom⟩

/-- Geometric complex multiplication is preserved by every extension of the ground field. -/
theorem HasGeometricCM.baseChange {A : AbelianVariety K} (h : HasGeometricCM A) (L : Type u)
    [Field L] [Algebra K L] : HasGeometricCM (A.baseChange L) :=
  hasGeometricCM_iff.mpr <|
    (isIsogeny_of_isIso (A.baseChangeTowerIso L (AlgebraicClosure L)).inv).hasCM_iff.mp
      (h.hasCM_baseChange (AlgebraicClosure L))

/-- Geometric complex multiplication is invariant under algebraic extensions of the ground field,
including inseparable ones. -/
@[simp]
theorem hasGeometricCM_baseChange_iff (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : HasGeometricCM (A.baseChange L) ↔ HasGeometricCM A := by
  rw [hasGeometricCM_iff, hasGeometricCM_iff_of_isAlgClosure A (AlgebraicClosure L)]
  exact (isIsogeny_of_isIso (A.baseChangeTowerIso L (AlgebraicClosure L)).hom).hasCM_iff

/-- An abelian variety with complex multiplication over `K` has geometric complex
multiplication. -/
theorem HasCM.hasGeometricCM {A : AbelianVariety K} (hA : HasCM A) : HasGeometricCM A :=
  hA.baseChange (AlgebraicClosure K)

/-- **Geometric complex multiplication is invariant under isogeny**, since an isogeny base
changes to an isogeny. -/
theorem IsIsogeny.hasGeometricCM_iff {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f) :
    HasGeometricCM A ↔ HasGeometricCM B :=
  (hf.baseChange (AlgebraicClosure K)).hasCM_iff

/-- **A finite product of abelian varieties with complex multiplication has complex
multiplication.** If each `E j` embeds in `End⁰(f j)` with `[E j : ℚ] = 2 * dim (f j)`, then
`∏ⱼ E j` embeds block-diagonally in `End⁰(∏ᶜ f)` (`AbelianVariety.tensorEndPiMap`), and
`[∏ⱼ E j : ℚ] = 2 * dim (∏ᶜ f)`. In particular a finite power of an abelian variety with complex
multiplication has complex multiplication. -/
theorem HasCM.piObj {J : Type v} [Finite J] {f : J → AbelianVariety K} (h : ∀ j, HasCM (f j)) :
    HasCM (∏ᶜ f) := by
  let := Fintype.ofFinite J
  choose E _ _ φ hφ _ _ hrank using h
  let φJ : (∀ j, E j) →ₐ[ℚ] ∀ j, End0 (f j) := AlgHom.pi fun j ↦ (φ j).comp (Pi.evalAlgHom ℚ E j)
  refine HasCM.intro ((tensorEndPiMap ℚ f).comp φJ)
    ((tensorEndPiMap_injective ℚ f).comp (Function.Injective.piMap hφ)) ?_
  rw [Module.finrank_pi_fintype, dim_piObj, Finset.mul_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hrank j

/-- The product `A × B` of two abelian varieties with complex multiplication has complex
multiplication. -/
theorem HasCM.prod {A B : AbelianVariety K} (hA : HasCM A) (hB : HasCM B) : HasCM (A.prod B) :=
  let e : ∏ᶜ pairFunction A B ≅ A.prod B :=
    (limit.isLimit (Discrete.functor (pairFunction A B))).conePointUniqueUpToIso
      (prod.binaryFanIsLimit A B)
  (isIsogeny_of_isIso e.hom).hasCM_iff.mp <| HasCM.piObj fun
    | .left => hA
    | .right => hB

/-- The product `A × B` of two abelian varieties with geometric complex multiplication has
geometric complex multiplication. -/
theorem HasGeometricCM.prod {A B : AbelianVariety K} (hA : HasGeometricCM A)
    (hB : HasGeometricCM B) : HasGeometricCM (A.prod B) :=
  hasGeometricCM_iff.mpr <|
    (isIsogeny_of_isIso (prod.baseChangeIso A B (AlgebraicClosure K)).inv).hasCM_iff.mp <|
      (hasGeometricCM_iff.mp hA).prod (hasGeometricCM_iff.mp hB)

end TauCeti.AlgebraicGeometry.AbelianVariety
