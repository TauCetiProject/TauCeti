/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Action
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# The Galois action on the étale cohomology of a scalar extension

Let `X` be a scheme over a commutative ring `R`, `Ω` an `R`-algebra and
`X_Ω = X ×_{Spec R} Spec Ω` the scalar extension (`TauCeti.genericFiber R Ω`), with projection
`pr : X_Ω ⟶ X`. An `R`-algebra automorphism `σ` of `Ω` gives the automorphism
`σ_X = id_X × Spec σ` of `X_Ω` over `X` (`TauCeti.genericFiberAut`), and hence, for an abelian
sheaf `F` on the small étale site of `X`, the automorphism `ρ(σ) := (σ_X)^♮` of
`Hⁿ(X_Ω, pr⁻¹ F)`: pull back along `σ_X`, then identify `σ_X⁻¹ pr⁻¹ F` with `pr⁻¹ F`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction`).

Both `σ ↦ σ_X` and `a ↦ a^♮` reverse composition, `(στ)_X = τ_X ∘ σ_X` and
`(a ∘ b)^♮ = b^♮ ∘ a^♮`, so `ρ(στ) = ρ(σ) ρ(τ)`: `ρ` is a left action of `Aut_R(Ω)` on
`Hⁿ(X_Ω, pr⁻¹ F)` by additive automorphisms, natural in `F` and compatible with the connecting
homomorphisms of short exact sequences of sheaves on `X`.

For a field `k` and `Ω = k^sep = SeparableClosure k`, composing with restriction from the absolute
Galois group `G_k = Field.absoluteGaloisGroup k` gives the Galois action of `G_k` on the étale
cohomology `Hⁿ(X_{k^sep}, pr⁻¹ F)` of the base change of a `k`-scheme to `k^sep`. For
`Ω = AlgebraicClosure k` the group `Aut_k(Ω)` is `G_k` itself, and the same construction acts on
the étale cohomology of the base change of `X` to an algebraic closure of `k`.

## Main declarations

* `TauCeti.smallEtaleGaloisAction R Ω toBase F n`: the left action
  `Aut_R(Ω) →* AddMonoid.End (Hⁿ(X_Ω, pr⁻¹ F))`, `σ ↦ (σ_X)^♮`.
* `TauCeti.smallEtaleGaloisAction_naturality`, `TauCeti.smallEtaleGaloisAction_δ`: naturality in
  the coefficient sheaf and compatibility with connecting homomorphisms.
* `TauCeti.smallEtaleAbsoluteGaloisAction k toBase F n`: the action of
  `Field.absoluteGaloisGroup k` on `Hⁿ(X_{k^sep}, pr⁻¹ F)` through restriction to `k^sep`.
* `TauCeti.smallEtaleGaloisStabilizer`, `TauCeti.smallEtaleAbsoluteGaloisStabilizer`: the
  stabiliser subgroups of a class for these two actions.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
* J. S. Milne, *Lectures on Étale Cohomology*, Theorem 14.9 and Remark 14.10.
* The Stacks Project, Tag 03QW.
-/

public section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry

namespace TauCeti

noncomputable section

section General

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- **The Galois action on the étale cohomology of a scalar extension.** For a scheme `X` over `R`,
an `R`-algebra `Ω` and an abelian sheaf `F` on the small étale site of `X`, the left action of the
`R`-algebra automorphisms of `Ω` on `Hⁿ(X_Ω, pr⁻¹ F)`, where `pr : X_Ω ⟶ X` is the projection of
the scalar extension: `σ` acts by `(σ_X)^♮`, the pullback along `σ_X = id_X × Spec σ` followed by
the identification `σ_X⁻¹ pr⁻¹ F ≅ pr⁻¹ F`. It is a homomorphism, `ρ(στ) = ρ(σ) ρ(τ)`, because
`σ ↦ σ_X` and `a ↦ a^♮` both reverse composition. -/
def smallEtaleGaloisAction (n : ℕ) :
    (Ω ≃ₐ[R] Ω) →* AddMonoid.End
      (Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :=
  ((genericFiberι R Ω toBase).smallEtaleCoverActionHom F n).comp (genericFiberAut R Ω toBase)

/-- `σ` acts by the cover action `(σ_X)^♮` of `σ_X = genericFiberMap R σ toBase`. -/
lemma smallEtaleGaloisAction_apply {n : ℕ} (σ : Ω ≃ₐ[R] Ω)
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω toBase F n σ x =
      (genericFiberι R Ω toBase).smallEtaleCoverAction (genericFiberMap R (σ : Ω →ₐ[R] Ω) toBase)
        (genericFiberMap_genericFiberι R _ toBase) F n x := by
  simp [smallEtaleGaloisAction]

/-- The Galois action is natural in the coefficient sheaf on `X`. -/
theorem smallEtaleGaloisAction_naturality (σ : Ω ≃ₐ[R] Ω)
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : F₁ ⟶ F₂) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F₁) n) :
    smallEtaleGaloisAction R Ω toBase F₂ n σ
        (Sheaf.H.map (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).map f)
          n x) =
      Sheaf.H.map (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).map f) n
        (smallEtaleGaloisAction R Ω toBase F₁ n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  exact Scheme.Hom.smallEtaleCoverAction_naturality _ _ _ f x

/-- The Galois action commutes with the connecting homomorphisms of a short exact sequence of
abelian sheaves on `X`, pulled back to `X_Ω`. -/
theorem smallEtaleGaloisAction_δ (σ : Ω ≃ₐ[R] Ω)
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj S.X₃)
      n₀) :
    smallEtaleGaloisAction R Ω toBase S.X₁ n₁ σ
        (Sheaf.H.δ (hS.map_of_exact ((genericFiberι R Ω toBase).smallEtalePullback
          AddCommGrpCat.{u})) n₀ n₁ h x) =
      Sheaf.H.δ (hS.map_of_exact ((genericFiberι R Ω toBase).smallEtalePullback
          AddCommGrpCat.{u})) n₀ n₁ h (smallEtaleGaloisAction R Ω toBase S.X₃ n₀ σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  exact Scheme.Hom.smallEtaleCoverAction_δ _ _ _ hS n₀ n₁ h x

/-- **The stabiliser of a class under the Galois action.** The subgroup of the `R`-algebra
automorphisms `σ` of `Ω` with `ρ(σ) x = x`, for a class `x` of `Hⁿ(X_Ω, pr⁻¹ F)`: the stabiliser
`MulAction.stabilizer` of `x` for the action of `Aut_R(Ω)` through
`TauCeti.smallEtaleGaloisAction`. -/
def smallEtaleGaloisStabilizer {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    Subgroup (Ω ≃ₐ[R] Ω) :=
  letI := MulAction.compHom
    (Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n)
    (smallEtaleGaloisAction R Ω toBase F n)
  MulAction.stabilizer (Ω ≃ₐ[R] Ω) x

/-- `σ` stabilises `x` exactly when `ρ(σ) x = x`. -/
@[simp]
lemma mem_smallEtaleGaloisStabilizer_iff {n : ℕ}
    {x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n}
    {σ : Ω ≃ₐ[R] Ω} :
    σ ∈ smallEtaleGaloisStabilizer R Ω toBase F x ↔ smallEtaleGaloisAction R Ω toBase F n σ x = x :=
  Iff.rfl

end General

section AbsoluteGaloisGroup

variable (k : Type u) [Field k] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of k))
variable [HasExt.{w}
  (Sheaf ((genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- **The Galois action on the étale cohomology of `X_{k^sep}`.** For a scheme `X` over a
field `k` and an abelian sheaf `F` on the small étale site of `X`, the left action of the absolute
Galois group `G_k = Field.absoluteGaloisGroup k` on `Hⁿ(X_{k^sep}, pr⁻¹ F)`, where
`X_{k^sep} = X ×_{Spec k} Spec k^sep` for the separable closure `k^sep = SeparableClosure k`:
`σ` acts through its restriction `σ|_{k^sep}` by `ρ(σ) = (σ|_{k^sep})_X^♮`. -/
def smallEtaleAbsoluteGaloisAction (n : ℕ) :
    Field.absoluteGaloisGroup k →* AddMonoid.End
      (Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
        AddCommGrpCat.{u}).obj F) n) :=
  (smallEtaleGaloisAction k (SeparableClosure k) toBase F n).comp
    (absoluteGaloisGroupRestrictEquiv k).toMonoidHom

/-- `σ ∈ G_k` acts on `Hⁿ(X_{k^sep}, pr⁻¹ F)` as its restriction to `k^sep` does. -/
lemma smallEtaleAbsoluteGaloisAction_apply {n : ℕ} (σ : Field.absoluteGaloisGroup k)
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    smallEtaleAbsoluteGaloisAction k toBase F n σ x =
      smallEtaleGaloisAction k (SeparableClosure k) toBase F n
        (absoluteGaloisGroupRestrictEquiv k σ) x :=
  (rfl)

/-- **The stabiliser of a class under the action of `G_k`.** The subgroup of the
`σ ∈ Field.absoluteGaloisGroup k` with `ρ(σ) x = x`, for a class `x` of `Hⁿ(X_{k^sep}, pr⁻¹ F)`:
the stabiliser `MulAction.stabilizer` of `x` for the action of `G_k` through
`TauCeti.smallEtaleAbsoluteGaloisAction`. -/
def smallEtaleAbsoluteGaloisStabilizer {n : ℕ}
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    Subgroup (Field.absoluteGaloisGroup k) :=
  letI := MulAction.compHom
    (Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n)
    (smallEtaleAbsoluteGaloisAction k toBase F n)
  MulAction.stabilizer (Field.absoluteGaloisGroup k) x

/-- `σ ∈ G_k` stabilises `x` exactly when `ρ(σ) x = x`. -/
@[simp]
lemma mem_smallEtaleAbsoluteGaloisStabilizer_iff {n : ℕ}
    {x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n} {σ : Field.absoluteGaloisGroup k} :
    σ ∈ smallEtaleAbsoluteGaloisStabilizer k toBase F x ↔
      smallEtaleAbsoluteGaloisAction k toBase F n σ x = x :=
  Iff.rfl

/-- The stabiliser of `x` in `G_k` is the preimage of its stabiliser in `Gal(k^sep/k)` under
restriction to `k^sep`. -/
lemma smallEtaleAbsoluteGaloisStabilizer_eq_comap {n : ℕ}
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    smallEtaleAbsoluteGaloisStabilizer k toBase F x =
      (smallEtaleGaloisStabilizer k (SeparableClosure k) toBase F x).comap
        (absoluteGaloisGroupRestrictEquiv k).toMonoidHom := by
  ext σ
  simp [smallEtaleAbsoluteGaloisAction]

end AbsoluteGaloisGroup

end

end TauCeti
