/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Cocharacter.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Norm
public import TauCeti.Algebra.AlgebraicGroup.NormTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.Bialgebra.GaloisDescent

/-!
# The norm of a cocharacter

Let `K` be a field, `B` a finite `K`-algebra and `G` a commutative group over `K`. A homomorphism
`f : Res_{B/K} 𝔾ₘ → G` over `K` has, over a field `L` that splits `B`, a cocharacter `f ∘ λ_τ` of
`G` for every `τ : B →ₐ[K] L`. These cocharacters determine `f`, and the automorphisms of `L` over
`K` permute them. If `K` is the fixed field of these automorphisms, then conversely every family of
cocharacters that they permute in this way descends to a homomorphism over `K`.

Suppose that the automorphisms of `L` over `K` also act transitively on the maps `B →ₐ[K] L`, for
example that `B` is a finite separable extension of a perfect field `K` and `L` is algebraically
closed. Fix one map `τ₀`. Then `f ↦ f ∘ λ_{τ₀}` identifies the homomorphisms `Res_{B/K} 𝔾ₘ → G` over
`K` with the cocharacters `μ` of `G` over `L` that are fixed by the stabilizer of `τ₀`, that is,
with the cocharacters defined over `B`. The homomorphism attached to `μ` is the norm
`N_{B/K} ∘ Res_{B/K} μ`. On points it is `s ↦ ∏ τ, (τ μ)(χ_τ(s))`, the product of the conjugates of
`μ`. The reflex norm of a torus in the theory of Shimura varieties is of this form.

Groups are given by their coordinate algebras, so a homomorphism `Res_{B/K} 𝔾ₘ → Spec H` is a
bialgebra map out of `H`.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.homOfCocharacters`: descent of a family of cocharacters.
* `TauCeti.Algebra.WeilRestriction.cocharacterNorm`: the norm of a cocharacter.

## Main results

* `TauCeti.Algebra.WeilRestriction.bialgHom_ext_multiplicativeGroupCocharacter_comp_map`: a
  homomorphism over `K` is determined by its cocharacters. By transitivity one of them is enough
  (`bialgHom_ext_multiplicativeGroupCocharacter_comp_map_of_isPretransitive`).
* `TauCeti.Algebra.WeilRestriction.eq_homOfCocharacters_iff` and
  `TauCeti.Algebra.WeilRestriction.eq_cocharacterNorm_iff`: the universal properties of the
  descended homomorphism and of the norm.
* `TauCeti.Algebra.WeilRestriction.baseChangePointsMulEquiv_mapDomain_cocharacterNorm`: the product
  formula.
* `TauCeti.Algebra.WeilRestriction.cocharacterNorm_comp`: functoriality in the group.
* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupNorm_comp_cocharacterNorm`: compatibility with
  the relative norm in a tower.
* `TauCeti.Algebra.WeilRestriction.cocharacterNorm_convMul`: multiplicativity in the cocharacter.
* `TauCeti.Algebra.WeilRestriction.mapDomain_cocharacterNorm_baseChangeCocharacter`: the norm of a
  cocharacter defined over `K` is its composite with the algebra norm.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §12, formulas
  (60) and (61), p. 114.
-/

public section

open WithConv TauCeti.Cocharacter
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

/-! ### Homomorphisms over `K` and their cocharacters over `L` -/

section CommRing

variable {K B L H : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [Field L] [Algebra K L] [Algebra.IsFiniteSplit L (L ⊗[K] B)]

/-- Let `f : Res_{B/K} 𝔾ₘ → G` be a homomorphism over `K`. An automorphism `σ` of `L` over `K` sends
the cocharacter `f ∘ λ_τ` of `G` to `f ∘ λ_{σ ∘ τ}`. -/
theorem scalarConjCocharacter_multiplicativeGroupCocharacter_comp_map [Semiring H]
    [Bialgebra K H] (σ : L ≃ₐ[K] L)
    (τ : B →ₐ[K] L) (f : H →ₐc[K] WeilRestriction K B B[T;T⁻¹]) :
    ((multiplicativeGroupCocharacter τ).comp
        (Bialgebra.TensorProduct.map (BialgHom.id L L) f)).scalarConjCocharacter σ =
      (multiplicativeGroupCocharacter (σ • τ)).comp
        (Bialgebra.TensorProduct.map (BialgHom.id L L) f) := by
  rw [BialgHom.scalarConjCocharacter_comp, scalarConjCocharacter_multiplicativeGroupCocharacter,
    BialgHom.scalarConj_baseChange]

/-- **The product formula over `K`.** Let `f : Res_{B/K} 𝔾ₘ → G` be a homomorphism over `K`. On a
point `x` with values in an `L`-algebra `A`, it is the product over `τ : B →ₐ[K] L` of the values
of the cocharacters `f ∘ λ_τ` at the units `χ_τ(x)`. -/
theorem baseChangePointsMulEquiv_mapDomain_eq_prod [Semiring H] [Bialgebra K H]
    [Coalgebra.IsCocomm K H] [Fintype (B →ₐ[K] L)]
    (f : H →ₐc[K] WeilRestriction K B B[T;T⁻¹]) {A : Type*} [CommRing A] [Algebra K A]
    [Algebra L A] [IsScalarTower K L A] (x : WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] A)) :
    AlgHom.baseChangePointsMulEquiv (K := L) (BialgHom.mapDomain f x) =
      ∏ τ : B →ₐ[K] L, pointsHom A ((multiplicativeGroupCocharacter τ).comp
          (Bialgebra.TensorProduct.map (BialgHom.id L L) f))
        ((multiplicativeGroupCharacter τ).characterValue A
          (AlgHom.baseChangePointsMulEquiv (K := L) x)) := by
  rw [BialgHom.baseChangePointsMulEquiv_mapDomain, ← mapDomain_cocharacterProd,
    cocharacterProd_multiplicativeGroupCocharacter_comp]

end CommRing

variable {K B L : Type*} [Field K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Field L] [Algebra K L] [Algebra.IsFiniteSplit L (L ⊗[K] B)]
  {H : Type*} [Semiring H] [Bialgebra K H]

/-- **Uniqueness.** Two homomorphisms `f g : Res_{B/K} 𝔾ₘ → G` over `K` are equal if over a field
`L` that splits `B` the cocharacters `f ∘ λ_τ` and `g ∘ λ_τ` are equal for every `τ : B →ₐ[K] L`. -/
theorem bialgHom_ext_multiplicativeGroupCocharacter_comp_map
    {f g : H →ₐc[K] WeilRestriction K B B[T;T⁻¹]}
    (h : ∀ τ : B →ₐ[K] L,
      (multiplicativeGroupCocharacter τ).comp (Bialgebra.TensorProduct.map (BialgHom.id L L) f) =
        (multiplicativeGroupCocharacter τ).comp
          (Bialgebra.TensorProduct.map (BialgHom.id L L) g)) :
    f = g := by
  have h₁ := bialgHom_ext_multiplicativeGroupCocharacter h
  refine BialgHom.ext fun x ↦ ?_
  apply Algebra.TensorProduct.includeRight_injective (R := K) (A := L) (algebraMap K L).injective
  simpa using DFunLike.congr_fun h₁ (1 ⊗ₜ x)

/-- **A homomorphism `Res_{B/K} 𝔾ₘ → G` over `K` is determined by one cocharacter.** Suppose that
the automorphisms of `L` over `K` act transitively on the maps `B →ₐ[K] L`, for example that `B` is
a field and `L` is algebraically closed. Then `f` is determined by `f ∘ λ_{τ₀}` for a single `τ₀`.
-/
theorem bialgHom_ext_multiplicativeGroupCocharacter_comp_map_of_isPretransitive
    [MulAction.IsPretransitive (L ≃ₐ[K] L) (B →ₐ[K] L)] (τ₀ : B →ₐ[K] L)
    {f g : H →ₐc[K] WeilRestriction K B B[T;T⁻¹]}
    (h : (multiplicativeGroupCocharacter τ₀).comp
        (Bialgebra.TensorProduct.map (BialgHom.id L L) f) =
      (multiplicativeGroupCocharacter τ₀).comp
        (Bialgebra.TensorProduct.map (BialgHom.id L L) g)) : f = g := by
  refine bialgHom_ext_multiplicativeGroupCocharacter_comp_map (L := L) fun τ ↦ ?_
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L) τ₀ τ
  rw [← scalarConjCocharacter_multiplicativeGroupCocharacter_comp_map, h,
    scalarConjCocharacter_multiplicativeGroupCocharacter_comp_map]

variable [Coalgebra.IsCocomm K H]

/-! ### Descent of families of cocharacters -/

variable [Algebra.IsInvariant K L (L ≃ₐ[K] L)]

omit [Algebra.IsFiniteSplit L (L ⊗[K] B)] in
/-- **Descent of a family of cocharacters.** Let `μ τ` be cocharacters over `L` of a commutative
group `G` over `K` such that `σ (μ τ) = μ (σ ∘ τ)` for the automorphisms `σ` of `L` over `K`. Then
the product `∏ τ, μ τ` is defined over `K`. -/
noncomputable def homOfCocharacters (μ : (B →ₐ[K] L) → (L ⊗[K] H →ₐc[L] L[T;T⁻¹]))
    (hμ : ∀ (σ : L ≃ₐ[K] L) τ, (μ τ).scalarConjCocharacter σ = μ (σ • τ)) :
    H →ₐc[K] WeilRestriction K B B[T;T⁻¹] :=
  (cocharacterProd μ).galoisDescend fun σ x ↦ by
    simp only [ScalarAut.tensorProductMap_eq_smul]
    refine (BialgHom.scalarConj_eq_self_iff σ _).mp ?_ x
    simp [hμ]

omit [Algebra.IsFiniteSplit L (L ⊗[K] B)] in
/-- Over `L`, the descended homomorphism is the product of the family. -/
@[simp]
theorem map_homOfCocharacters (μ : (B →ₐ[K] L) → (L ⊗[K] H →ₐc[L] L[T;T⁻¹]))
    (hμ : ∀ (σ : L ≃ₐ[K] L) τ, (μ τ).scalarConjCocharacter σ = μ (σ • τ)) :
    Bialgebra.TensorProduct.map (BialgHom.id L L) (homOfCocharacters μ hμ) = cocharacterProd μ :=
  BialgHom.map_galoisDescend _ _

/-- **The universal property of the descended homomorphism.** It is the only homomorphism over `K`
that restricts to `μ τ` along `λ_τ` for every `τ`. -/
theorem eq_homOfCocharacters_iff {μ : (B →ₐ[K] L) → (L ⊗[K] H →ₐc[L] L[T;T⁻¹])}
    (hμ : ∀ (σ : L ≃ₐ[K] L) τ, (μ τ).scalarConjCocharacter σ = μ (σ • τ))
    {f : H →ₐc[K] WeilRestriction K B B[T;T⁻¹]} :
    f = homOfCocharacters μ hμ ↔ ∀ τ, (multiplicativeGroupCocharacter τ).comp
      (Bialgebra.TensorProduct.map (BialgHom.id L L) f) = μ τ := by
  refine ⟨fun h τ ↦ by simp [h], fun h ↦
    bialgHom_ext_multiplicativeGroupCocharacter_comp_map (L := L) fun τ ↦ ?_⟩
  rw [h, map_homOfCocharacters, multiplicativeGroupCocharacter_comp_cocharacterProd]

/-! ### The norm of a cocharacter -/

section Norm

variable [MulAction.IsPretransitive (L ≃ₐ[K] L) (B →ₐ[K] L)]

variable (τ₀ : B →ₐ[K] L) (μ : L ⊗[K] H →ₐc[L] L[T;T⁻¹])
  (hμ : ∀ σ : L ≃ₐ[K] L, σ • τ₀ = τ₀ → μ.scalarConjCocharacter σ = μ)

/-- **The norm of a cocharacter.** Let `μ` be a cocharacter over `L` of a commutative group `G` over
`K`, fixed by the automorphisms of `L` over `K` that fix `τ₀ : B →ₐ[K] L`; for a subfield `B` of `L`
this says that `μ` is defined over `B`. The norm of `μ` is the homomorphism
`N_{B/K} ∘ Res_{B/K} μ : Res_{B/K} 𝔾ₘ → G` over `K`. It is constructed by descent from the product
of the conjugates of `μ`, and it is the only homomorphism whose composite with `λ_{τ₀}` is `μ`
(`eq_cocharacterNorm_iff`). -/
noncomputable def cocharacterNorm : H →ₐc[K] WeilRestriction K B B[T;T⁻¹] :=
  homOfCocharacters
    (fun τ ↦ μ.scalarConjCocharacter (MulAction.exists_smul_eq (L ≃ₐ[K] L) τ₀ τ).choose)
    fun σ τ ↦ by
      rw [← BialgHom.scalarConjCocharacter_mul]
      refine BialgHom.scalarConjCocharacter_eq_of_smul_eq hμ ?_
      rw [mul_smul, (MulAction.exists_smul_eq (L ≃ₐ[K] L) τ₀ τ).choose_spec,
        (MulAction.exists_smul_eq (L ≃ₐ[K] L) τ₀ (σ • τ)).choose_spec]

/-- The norm of `μ` restricts along `λ_{τ₀}` to `μ`. -/
@[simp]
theorem multiplicativeGroupCocharacter_comp_map_cocharacterNorm :
    (multiplicativeGroupCocharacter τ₀).comp
      (Bialgebra.TensorProduct.map (BialgHom.id L L) (cocharacterNorm τ₀ μ hμ)) = μ := by
  rw [cocharacterNorm, map_homOfCocharacters, multiplicativeGroupCocharacter_comp_cocharacterProd]
  exact hμ _ (MulAction.exists_smul_eq (L ≃ₐ[K] L) τ₀ τ₀).choose_spec

variable {μ} in
/-- **The universal property of the norm.** -/
theorem eq_cocharacterNorm_iff {f : H →ₐc[K] WeilRestriction K B B[T;T⁻¹]} :
    f = cocharacterNorm τ₀ μ hμ ↔ (multiplicativeGroupCocharacter τ₀).comp
      (Bialgebra.TensorProduct.map (BialgHom.id L L) f) = μ := by
  refine ⟨fun h ↦ h ▸ multiplicativeGroupCocharacter_comp_map_cocharacterNorm τ₀ μ hμ, fun h ↦
    bialgHom_ext_multiplicativeGroupCocharacter_comp_map_of_isPretransitive τ₀ ?_⟩
  rw [h, multiplicativeGroupCocharacter_comp_map_cocharacterNorm]

/-- The norm of `μ` restricts along `λ_{σ ∘ τ₀}` to the conjugate `σ μ`. -/
theorem multiplicativeGroupCocharacter_smul_comp_map_cocharacterNorm (σ : L ≃ₐ[K] L) :
    (multiplicativeGroupCocharacter (σ • τ₀)).comp
      (Bialgebra.TensorProduct.map (BialgHom.id L L) (cocharacterNorm τ₀ μ hμ)) =
        μ.scalarConjCocharacter σ := by
  rw [← scalarConjCocharacter_multiplicativeGroupCocharacter_comp_map,
    multiplicativeGroupCocharacter_comp_map_cocharacterNorm]

/-- **The product formula for the norm.** On a point `x` of `Res_{B/K} 𝔾ₘ` with values in an
`L`-algebra, the norm of `μ` is the product over `τ : B →ₐ[K] L` of the conjugates of `μ` evaluated
at the units `χ_τ(x)`. Here `s τ` is any automorphism with `s τ ∘ τ₀ = τ`. -/
theorem baseChangePointsMulEquiv_mapDomain_cocharacterNorm [Fintype (B →ₐ[K] L)]
    {s : (B →ₐ[K] L) → (L ≃ₐ[K] L)} (hs : ∀ τ, s τ • τ₀ = τ) {A : Type*} [CommRing A]
    [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    (x : WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] A)) :
    AlgHom.baseChangePointsMulEquiv (K := L) (BialgHom.mapDomain (cocharacterNorm τ₀ μ hμ) x) =
      ∏ τ, pointsHom A (μ.scalarConjCocharacter (s τ))
        ((multiplicativeGroupCharacter τ).characterValue A
          (AlgHom.baseChangePointsMulEquiv (K := L) x)) := by
  rw [baseChangePointsMulEquiv_mapDomain_eq_prod (L := L)]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [← multiplicativeGroupCocharacter_smul_comp_map_cocharacterNorm τ₀ μ hμ, hs]

/-- **The norm is functorial in the group.** For a homomorphism `f : G → G'` over `K`, the composite
of `f` with the norm of `μ` is the norm of `f ∘ μ`. -/
theorem cocharacterNorm_comp {H' : Type*} [Semiring H'] [Bialgebra K H']
    [Coalgebra.IsCocomm K H'] (f : H' →ₐc[K] H) :
    (cocharacterNorm τ₀ μ hμ).comp f =
      cocharacterNorm τ₀ (μ.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) f))
        fun σ hσ ↦ by
          rw [BialgHom.scalarConjCocharacter_comp, hμ σ hσ, BialgHom.scalarConj_baseChange] := by
  rw [eq_cocharacterNorm_iff, TauCeti.Bialgebra.TensorProduct.map_id_comp, ← BialgHom.comp_assoc,
    multiplicativeGroupCocharacter_comp_map_cocharacterNorm]

omit [Algebra.IsFiniteSplit L (L ⊗[K] B)] in
/-- **The norm of a cocharacter in a tower.** Let `C/B/K` be a tower and `τ₀ : C →ₐ[K] L`. If `μ` is
fixed by the automorphisms of `L` over `K` that fix the restriction of `τ₀` to `B`, then the norm of
`μ` from `C` is the relative norm `N_{C/B}` followed by the norm of `μ` from `B`. -/
theorem multiplicativeGroupNorm_comp_cocharacterNorm {C : Type*} [CommRing C] [Algebra K C]
    [Algebra B C] [IsScalarTower K B C] [Module.Finite K C] [Module.Finite B C] [Module.Free B C]
    [Algebra.IsFiniteSplit L (L ⊗[K] C)] [MulAction.IsPretransitive (L ≃ₐ[K] L) (C →ₐ[K] L)]
    (τ₀ : C →ₐ[K] L) (μ : L ⊗[K] H →ₐc[L] L[T;T⁻¹])
    (hμ : ∀ σ : L ≃ₐ[K] L, σ • τ₀.domRestrict B = τ₀.domRestrict B →
      μ.scalarConjCocharacter σ = μ) :
    (multiplicativeGroupNorm K B C).comp (cocharacterNorm (τ₀.domRestrict B) μ hμ) =
      cocharacterNorm τ₀ μ fun σ hσ ↦
        hμ σ (AlgHom.ext fun b ↦ DFunLike.congr_fun hσ (algebraMap B C b)) := by
  -- `L ⊗[K] B` is a subalgebra of `L ⊗[K] C`, so `L` splits `B`
  have : Nontrivial C := τ₀.toRingHom.domain_nontrivial
  have : Algebra.IsFiniteSplit L (L ⊗[K] B) :=
    .of_injective (Algebra.TensorProduct.map (AlgHom.id L L) (IsScalarTower.toAlgHom K B C))
      (Module.Flat.lTensor_preserves_injective_linearMap (M := L)
        (IsScalarTower.toAlgHom K B C).toLinearMap (FaithfulSMul.algebraMap_injective B C))
  rw [eq_cocharacterNorm_iff, TauCeti.Bialgebra.TensorProduct.map_id_comp, ← BialgHom.comp_assoc,
    multiplicativeGroupCocharacter_comp_map_multiplicativeGroupNorm,
    multiplicativeGroupCocharacter_comp_map_cocharacterNorm]

/-- The norm of the cocharacter `λ_{τ₀}` of `Res_{B/K} 𝔾ₘ` is the identity. -/
@[simp]
theorem cocharacterNorm_multiplicativeGroupCocharacter :
    cocharacterNorm τ₀ (multiplicativeGroupCocharacter τ₀) (fun σ hσ ↦ by
      rw [scalarConjCocharacter_multiplicativeGroupCocharacter, hσ]) =
        BialgHom.id K (WeilRestriction K B B[T;T⁻¹]) := by
  rw [eq_comm, eq_cocharacterNorm_iff, TauCeti.Bialgebra.TensorProduct.map_id, BialgHom.comp_id]

/-- The norm of the trivial cocharacter is the trivial homomorphism. -/
@[simp]
theorem cocharacterNorm_trivialCocharacter :
    cocharacterNorm τ₀ (trivialCocharacter L (L ⊗[K] H))
        (fun σ _ ↦ BialgHom.scalarConjCocharacter_trivialCocharacter σ) =
      (1 : WithConv (H →ₐc[K] WeilRestriction K B B[T;T⁻¹])).ofConv := by
  rw [eq_comm, eq_cocharacterNorm_iff]
  apply WithConv.toConv_injective
  simpa using map_one
    ((BialgHom.convPostcomp (L ⊗[K] H) (multiplicativeGroupCocharacter τ₀)).comp
      (BialgHom.convBaseChange (WeilRestriction K B B[T;T⁻¹]) H L))

/-- The norm of a product of cocharacters is the product of the norms. -/
theorem cocharacterNorm_convMul {μ ν : WithConv (L ⊗[K] H →ₐc[L] L[T;T⁻¹])}
    (hμ : ∀ σ : L ≃ₐ[K] L, σ • τ₀ = τ₀ → μ.ofConv.scalarConjCocharacter σ = μ.ofConv)
    (hν : ∀ σ : L ≃ₐ[K] L, σ • τ₀ = τ₀ → ν.ofConv.scalarConjCocharacter σ = ν.ofConv) :
    cocharacterNorm τ₀ (μ * ν).ofConv
        (fun σ hσ ↦ by simp [hμ σ hσ, hν σ hσ]) =
      (toConv (cocharacterNorm τ₀ μ.ofConv hμ) *
        toConv (cocharacterNorm τ₀ ν.ofConv hν)).ofConv := by
  rw [eq_comm, eq_cocharacterNorm_iff]
  apply WithConv.toConv_injective
  simpa using map_mul
    ((BialgHom.convPostcomp (L ⊗[K] H) (multiplicativeGroupCocharacter τ₀)).comp
      (BialgHom.convBaseChange (WeilRestriction K B B[T;T⁻¹]) H L))
    (toConv (cocharacterNorm τ₀ μ.ofConv hμ)) (toConv (cocharacterNorm τ₀ ν.ofConv hν))

/-- The case of `mapDomain_cocharacterNorm_baseChangeCocharacter` for points in an `L`-algebra. -/
private theorem mapDomain_cocharacterNorm_baseChangeCocharacter_aux (l : H →ₐc[K] K[T;T⁻¹])
    {A : Type*} [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    (x : WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] A)) :
    BialgHom.mapDomain (cocharacterNorm τ₀ (l.baseChangeCocharacter L) fun σ _ ↦
        BialgHom.scalarConjCocharacter_baseChangeCocharacter σ l) x =
      pointsHom A l (NormTorus.norm K B A (multiplicativeGroupPoints K B A x)) := by
  have := Fintype.ofFinite (B →ₐ[K] L)
  choose s hs using fun τ : B →ₐ[K] L ↦ MulAction.exists_smul_eq (L ≃ₐ[K] L) τ₀ τ
  apply (AlgHom.baseChangePointsMulEquiv (k := K) (K := L)).injective
  rw [baseChangePointsMulEquiv_mapDomain_cocharacterNorm τ₀ _ _ hs,
    baseChangePointsMulEquiv_pointsHom]
  simp only [BialgHom.scalarConjCocharacter_baseChangeCocharacter, ← map_prod]
  congr 1
  ext
  rw [NormTorus.coe_norm_eq_prod_algHom L, Units.coe_prod]
  exact Finset.prod_congr rfl fun τ _ ↦ val_characterValue_multiplicativeGroupCharacter τ x

/-- **The norm of a cocharacter defined over `K`.** If `μ` is the base change of a cocharacter `l`
of `G` over `K`, its norm sends a point `x` of `Res_{B/K} 𝔾ₘ` to `l (N_{B/K}(x))`, where `N_{B/K}`
is the algebra norm of `B`. -/
theorem mapDomain_cocharacterNorm_baseChangeCocharacter (l : H →ₐc[K] K[T;T⁻¹]) {A : Type*}
    [CommRing A] [Algebra K A] (x : WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] A)) :
    BialgHom.mapDomain (cocharacterNorm τ₀ (l.baseChangeCocharacter L) fun σ _ ↦
        BialgHom.scalarConjCocharacter_baseChangeCocharacter σ l) x =
      pointsHom A l (NormTorus.norm K B A (multiplicativeGroupPoints K B A x)) := by
  -- both sides are natural in `A`, so we may replace `A` by the `L`-algebra `L ⊗[K] A`
  let i : A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.includeRight
  apply AlgHom.mapValue_injective (φ := i)
    (Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective)
  rw [← BialgHom.mapDomain_mapValue_apply, mapDomain_cocharacterNorm_baseChangeCocharacter_aux,
    mapValue_pointsHom]
  congr 1
  rw [AlgHom.mapValue_apply, multiplicativeGroupPoints_naturality, NormTorus.norm_unitsMap_lTensor]
  exact Units.ext (by simp [i])

end Norm

end TauCeti.Algebra.WeilRestriction
