/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Cohomology

/-!
# Formal `A∞` algebras

The cohomology `H(A)` of an `A∞` algebra `A` is a graded nonunital algebra, hence an `A∞`
algebra with zero `m₁`, the cohomology product as `m₂`, and no higher operations; this is
`AInfinityAlgebra.cohomologyAInfinityAlgebra`, and it is minimal.  The algebra `A` is *formal*
when it admits an `A∞` quasi-isomorphism to this `A∞` algebra.  Over a field every `A∞`
quasi-isomorphism has a quasi-isomorphism in the opposite direction, built from minimal models
(`TauCeti.AInfinityHom.IsQuasiIso.quasiInverse`), so there the direction of the
quasi-isomorphism is immaterial, and formality is invariant under quasi-isomorphism.
Minimal models are exactly what distinguishes the two notions: a minimal algebra is identified
with its cohomology as a graded algebra via `m₂`, while formality additionally asks that its higher
operations can be removed up to quasi-isomorphism.

Formality is reflected along quasi-isomorphisms: if `A ⟶ B` is a quasi-isomorphism and `B` is
formal, then so is `A`, because a quasi-isomorphism identifies the two cohomology algebras
compatibly with their gradings.  A minimal algebra whose operations above arity two vanish is
formal, since the class map is then a strict isomorphism onto its cohomology; in particular a
graded nonunital algebra with zero differential is formal.

## Main definitions

* `TauCeti.AInfinityAlgebra.IsFormal`: existence of an `A∞` quasi-isomorphism to
  `cohomologyAInfinityAlgebra`.
* `TauCeti.AInfinityAlgebra.IsMinimal.toCohomology`: the identification of a minimal algebra with
  its cohomology, as a strict morphism out of any minimal structure with the same grading and `m₂`
  and no higher operations.

## Main results

* `TauCeti.AInfinityAlgebra.IsMinimal.isFormal`: a minimal algebra with vanishing higher operations
  is formal. `TauCeti.IsNonUnitalDGAlgebra.isFormal_toAInfinityAlgebra_of_differential_eq_zero`
  applies this to DG algebras with zero differential.
* `TauCeti.AInfinityAlgebra.IsFormal.of_isQuasiIso`: formality is reflected along
  quasi-isomorphisms; `TauCeti.AInfinityHom.IsIso.isFormal_iff` deduces invariance under `A∞`
  isomorphism.
* `TauCeti.AInfinityAlgebra.IsMinimal.isFormal_iff_exists_isIso`: a minimal `A∞` structure with
  the grading and binary operation of a graded algebra is formal exactly when it is `A∞` isomorphic
  to that graded algebra.
* `TauCeti.AInfinityAlgebra.isFormal_iff_exists_isQuasiIso_from_cohomology`: over a field, an `A∞`
  algebra is formal exactly when its cohomology algebra has an `A∞` quasi-isomorphism to it.
* `TauCeti.AInfinityHom.IsQuasiIso.isFormal_iff`: over a field, formality is invariant under
  quasi-isomorphism.
* `TauCeti.AInfinityAlgebra.isFormal_iff_exists_isIso_minimalModel`: over a field, an `A∞` algebra
  is formal exactly when its minimal model is `A∞` isomorphic to its cohomology algebra.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3.3 and 3.4.
* T. Kadeishvili, *The algebraic structure in the homology of an `A(∞)`-algebra*.
-/

public section

namespace TauCeti

universe uR uA uB

variable {R : Type uR} {A : Type uA} {B : Type uB} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

namespace AInfinityAlgebra

/-! ### Formality -/

/-- An `A∞` algebra is **formal** when it admits an `A∞` quasi-isomorphism to its cohomology,
regarded as an `A∞` algebra whose only nonzero operation is the cohomology product `m₂`. -/
def IsFormal (𝒜 : AInfinityAlgebra R A) : Prop :=
  ∃ f : AInfinityHom 𝒜 𝒜.cohomologyAInfinityAlgebra, f.IsQuasiIso

/-- An `A∞` algebra is formal exactly when it has a quasi-isomorphism to its cohomology `A∞`
algebra. -/
theorem isFormal_def (𝒜 : AInfinityAlgebra R A) :
    𝒜.IsFormal ↔ ∃ f : AInfinityHom 𝒜 𝒜.cohomologyAInfinityAlgebra, f.IsQuasiIso := Iff.rfl

variable {𝒜 : AInfinityAlgebra R A} {ℬ : AInfinityAlgebra R B}

/-- Formality is reflected along quasi-isomorphisms: if `𝒜 ⟶ ℬ` is a quasi-isomorphism and `ℬ` is
formal, then `𝒜` is formal. -/
theorem IsFormal.of_isQuasiIso {f : AInfinityHom 𝒜 ℬ} (hf : f.IsQuasiIso) (hℬ : ℬ.IsFormal) :
    𝒜.IsFormal := by
  obtain ⟨g, hg⟩ := hℬ
  exact ⟨(hf.cohomologyStrictHomInv).toAInfinityHom.comp (g.comp f),
    hf.isQuasiIso_cohomologyStrictHomInv.comp (hg.comp hf)⟩

namespace IsMinimal

variable {ℋ : AInfinityAlgebra R A}

/-- For a minimal `𝒜`, and a minimal `A∞` structure `ℋ` on the same graded module with the same
binary operation and no operations above arity two, the identification of `A` with the cohomology
of `𝒜`, as a strict morphism from `ℋ` to the cohomology `A∞` algebra of `𝒜`.  Taking `ℋ = 𝒜`
identifies a minimal algebra with vanishing higher operations with its cohomology. -/
noncomputable def toCohomology (h : 𝒜.IsMinimal) (hℋ : ℋ.IsMinimal)
    (hm : ∀ n, 3 ≤ n → ℋ.m n = 0) (hG : 𝒜.grading = ℋ.grading) (h₂ : 𝒜.m 2 = ℋ.m 2) :
    AInfinityStrictHom ℋ 𝒜.cohomologyAInfinityAlgebra :=
  .ofMapMTwo hℋ 𝒜.isMinimal_cohomologyAInfinityAlgebra hm
    (fun _ ↦ 𝒜.cohomologyAInfinityAlgebra_m_of_three_le) h.cohomologyEquiv.toLinearMap
    (by rw [← hG, cohomologyAInfinityAlgebra_grading]; exact h.isHomogeneous_cohomologyEquiv)
    fun a b ↦ by
      rw [cohomologyAInfinityAlgebra_m_two_apply, ← h₂]
      exact h.cohomologyEquiv_m_two a b

/-- The strict morphism `toCohomology` is the identification of a minimal algebra with its
cohomology. -/
@[simp]
theorem coe_toCohomology (h : 𝒜.IsMinimal) (hℋ : ℋ.IsMinimal) (hm : ∀ n, 3 ≤ n → ℋ.m n = 0)
    (hG : 𝒜.grading = ℋ.grading) (h₂ : 𝒜.m 2 = ℋ.m 2) :
    ⇑(h.toCohomology hℋ hm hG h₂) = h.cohomologyEquiv := by
  rw [toCohomology, AInfinityStrictHom.coe_ofMapMTwo, LinearEquiv.coe_toLinearMap]

/-- The strict morphism `toCohomology` is bijective. -/
theorem bijective_toCohomology (h : 𝒜.IsMinimal) (hℋ : ℋ.IsMinimal)
    (hm : ∀ n, 3 ≤ n → ℋ.m n = 0) (hG : 𝒜.grading = ℋ.grading) (h₂ : 𝒜.m 2 = ℋ.m 2) :
    Function.Bijective (h.toCohomology hℋ hm hG h₂) := by
  rw [coe_toCohomology]
  exact h.cohomologyEquiv.bijective

/-- A minimal `A∞` algebra whose operations of arity at least three vanish is formal: the
identification with its cohomology is a strict isomorphism. -/
theorem isFormal (h : 𝒜.IsMinimal) (hm : ∀ n, 3 ≤ n → 𝒜.m n = 0) : 𝒜.IsFormal := by
  refine ⟨(h.toCohomology h hm rfl rfl).toAInfinityHom, ?_⟩
  rw [AInfinityHom.isQuasiIso_iff_linearPart_bijective h 𝒜.isMinimal_cohomologyAInfinityAlgebra,
    AInfinityStrictHom.linearPart_toAInfinityHom]
  exact h.bijective_toCohomology h hm rfl rfl

/-- A minimal `A∞` structure `𝒜` with the grading and the binary operation of a minimal `ℋ`
without operations above arity two is formal exactly when it is `A∞` isomorphic to `ℋ`. -/
theorem isFormal_iff_exists_isIso (h : 𝒜.IsMinimal) (hℋ : ℋ.IsMinimal)
    (hm : ∀ n, 3 ≤ n → ℋ.m n = 0) (hG : 𝒜.grading = ℋ.grading) (h₂ : 𝒜.m 2 = ℋ.m 2) :
    𝒜.IsFormal ↔ ∃ f : AInfinityHom 𝒜 ℋ, f.IsIso := by
  refine ⟨fun h𝒜 ↦ ?_, fun ⟨f, hf⟩ ↦ (hℋ.isFormal hm).of_isQuasiIso hf.isQuasiIso⟩
  obtain ⟨g, hg⟩ := (isFormal_def 𝒜).1 h𝒜
  -- Follow `g : 𝒜 ⟶ H(𝒜)` by the inverse of the identification `ℋ ≅ H(𝒜)`.
  let s := (h.toCohomology hℋ hm hG h₂).toAInfinityHom
  have hs : Function.Bijective s.linearPart := by
    rw [AInfinityStrictHom.linearPart_toAInfinityHom, AInfinityStrictHom.coe_toLinearMap]
    exact h.bijective_toCohomology hℋ hm hG h₂
  exact ⟨(s.inverse hs).comp g, (AInfinityHom.isIso_inverse s hs).comp
    (hg.isIso h 𝒜.isMinimal_cohomologyAInfinityAlgebra)⟩

end IsMinimal

end AInfinityAlgebra

namespace AInfinityHom

/-- Formality of an `A∞` algebra is invariant under `A∞` isomorphism. -/
theorem IsIso.isFormal_iff {𝒜 : AInfinityAlgebra R A} {ℬ : AInfinityAlgebra R B}
    {f : AInfinityHom 𝒜 ℬ} (hf : f.IsIso) : 𝒜.IsFormal ↔ ℬ.IsFormal :=
  ⟨fun h𝒜 ↦ h𝒜.of_isQuasiIso (f.isIso_inverse hf.linearPart_bijective).isQuasiIso,
    fun hℬ ↦ hℬ.of_isQuasiIso hf.isQuasiIso⟩

end AInfinityHom

/-! ### Formality over a field -/

section Field

variable {K : Type*} [Field K] [Module K A] [Module K B]

namespace AInfinityHom

/-- Over a field, **formality is invariant under quasi-isomorphism**: if `𝒜 ⟶ ℬ` is an `A∞`
quasi-isomorphism, then `𝒜` is formal exactly when `ℬ` is.  Formality of `ℬ` passes back to `𝒜`
over any commutative ring (`TauCeti.AInfinityAlgebra.IsFormal.of_isQuasiIso`); over a field it also
passes forward, along the quasi-inverse. -/
theorem IsQuasiIso.isFormal_iff {𝒜 : AInfinityAlgebra K A} {ℬ : AInfinityAlgebra K B}
    {f : AInfinityHom 𝒜 ℬ} (hf : f.IsQuasiIso) : 𝒜.IsFormal ↔ ℬ.IsFormal :=
  ⟨fun h𝒜 ↦ h𝒜.of_isQuasiIso hf.isQuasiIso_quasiInverse, fun hℬ ↦ hℬ.of_isQuasiIso hf⟩

end AInfinityHom

namespace AInfinityAlgebra

variable {𝒜 : AInfinityAlgebra K A}

/-- Over a field, **formality does not depend on the direction of the quasi-isomorphism**: an
`A∞` algebra is formal exactly when its cohomology algebra, with no operations besides `m₂`, has
an `A∞` quasi-isomorphism to it. -/
theorem isFormal_iff_exists_isQuasiIso_from_cohomology :
    𝒜.IsFormal ↔ ∃ g : AInfinityHom 𝒜.cohomologyAInfinityAlgebra 𝒜, g.IsQuasiIso :=
  (isFormal_def 𝒜).trans exists_isQuasiIso_comm

/-- Over a field, an `A∞` algebra is formal exactly when its minimal model on cohomology is `A∞`
isomorphic to the cohomology algebra with no operations besides `m₂`. -/
theorem isFormal_iff_exists_isIso_minimalModel :
    𝒜.IsFormal ↔
      ∃ f : AInfinityHom 𝒜.minimalModel 𝒜.cohomologyAInfinityAlgebra, f.IsIso := by
  have h₂ : 𝒜.minimalModel.m 2 = 𝒜.cohomologyAInfinityAlgebra.m 2 := MultilinearMap.ext fun x ↦ by
    -- `minimalModel_m_two` is stated on a pair `![a, b]`, so write the tuple as one.
    have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [cohomologyAInfinityAlgebra_m_two_apply, ← minimalModel_m_two, ← hx]
  rw [𝒜.isQuasiIso_minimalModelProjection.isFormal_iff]
  exact 𝒜.isMinimal_minimalModel.isFormal_iff_exists_isIso
    𝒜.isMinimal_cohomologyAInfinityAlgebra (fun _ ↦ 𝒜.cohomologyAInfinityAlgebra_m_of_three_le)
    (by rw [minimalModel_grading, cohomologyAInfinityAlgebra_grading]) h₂

end AInfinityAlgebra

end Field

/-- The `A∞` algebra of a nonunital DG algebra with vanishing differential is formal. -/
theorem IsNonUnitalDGAlgebra.isFormal_toAInfinityAlgebra_of_differential_eq_zero
    {A : Type uA} [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
    {d : A →ₗ[R] A} (h : IsNonUnitalDGAlgebra 𝒜 d) (hd : d = 0) :
    h.toAInfinityAlgebra.IsFormal :=
  ((h.isMinimal_toAInfinityAlgebra_iff).2 hd).isFormal fun _ hn ↦
    h.toAInfinityAlgebra_m_of_three_le hn

/-- The `A∞` algebra of a graded nonunital algebra with zero differential is formal. -/
theorem IsNonUnitalDGAlgebra.isFormal_toAInfinityAlgebra_zero {A : Type uA} [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (𝒜 : ℤ → Submodule R A)
    [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜] :
    (isNonUnitalDGAlgebra_zero 𝒜 (R := R)).toAInfinityAlgebra.IsFormal :=
  (isNonUnitalDGAlgebra_zero 𝒜).isFormal_toAInfinityAlgebra_of_differential_eq_zero rfl

end TauCeti
