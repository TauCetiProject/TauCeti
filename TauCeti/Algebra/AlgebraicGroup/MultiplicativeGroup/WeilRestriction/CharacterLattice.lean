/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Embeddings
public import TauCeti.RingTheory.TotallySplit
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange

/-!
# The character lattice of the Weil restriction of the multiplicative group

Let `B` be a commutative `K`-algebra that is finitely generated and projective as a `K`-module, and
let `Ω` be a commutative `K`-algebra. Every `K`-algebra map `τ : B →ₐ[K] Ω` gives a character
`χ_τ` of `Res_{B/K} 𝔾ₘ` over `Ω`: on the points `(B ⊗[K] R)ˣ` over an `Ω`-algebra `R` it is
`b ⊗ r ↦ τ(b) r`.

Suppose that `Ω` is a field which splits `B`, for example a separably closed field when `B` is
finite étale over the field `K`. Then `B ⊗[K] R` is the product of copies of `R` indexed by the
maps `τ`, so the characters `χ_τ` identify `Res_{B/K} 𝔾ₘ` over `Ω` with the split torus
`∏_τ 𝔾ₘ`. Hence the characters over `Ω` are the free abelian group on the maps `τ`. An automorphism
`σ` of `Ω` over `K` sends `χ_τ` to `χ_{σ ∘ τ}`. For `Ω` an algebraic closure of `K` this is

```text
X^*(Res_{B/K} 𝔾ₘ) = ℤ[Hom_K(B, Ω)],
```

an isomorphism of representations of the absolute Galois group, with the permutation
representation on the right. For a finite separable field extension `B` of `K`, the maps
`B →ₐ[K] Ω` are the embeddings of `B`, and their values are separable over `K`. For `ℂ/ℝ` the
lattice is `ℤ²`, and complex conjugation exchanges the two basis vectors.

## Main declarations

In the namespace `TauCeti.Algebra.WeilRestriction`:

* `algHomCharacter τ`: the character `χ_τ` of `Res_{B/K} 𝔾ₘ` over `Ω`.
* `apply_algHomCharacter`: the value of `χ_τ` at a point.
* `smul_algHomCharacter`: `σ • χ_τ = χ_{σ • τ}`.
* `multiplicativeGroupSplitting`: the bialgebra isomorphism
  `Ω[ℤ^{Hom_K(B, Ω)}] ≃ₐc[Ω] Ω ⊗[K] Res_{B/K} 𝔾ₘ`, for a field `Ω` that splits `B`.
* `characterEquiv`: the additive isomorphism from `ℤ[Hom_K(B, Ω)]` to the characters over `Ω`, and
  `characterEquiv_ofMulAction`: it commutes with the automorphisms of `Ω` over `K`.
* `geometricCharacterRepresentationEquiv`: **`X^*(Res_{B/K} 𝔾ₘ) = ℤ[Hom_K(B, Kᵃˡ)]`** as
  representations of the absolute Galois group, for `B` finite étale over a field `K`.
* `torus_multiplicativeGroup`: for such `B` the group `Res_{B/K} 𝔾ₘ` is a torus.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. II*, Publ. Math. IHÉS 60 (1984),
  §1.5.17, pp. 31–32.
* J. S. Milne, *Algebraic Groups* (2017), Lemma 14.39, p. 238.
-/

public section

open MonoidAlgebra WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

/-! ### Instances on the coordinate ring

The instances on `WeilRestriction K B H` use the `B`-algebra structure of `H` that comes from its
bialgebra structure. For `H = B[T;T⁻¹]` instance search must first find that bialgebra structure.
This exceeds the default `maxSynthPendingDepth` when the search starts at the group of characters
of `Ω ⊗[K] WeilRestriction K B B[T;T⁻¹]`. The two shortcuts below are the general instances. -/

section Instances

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B]

/-- The bialgebra structure of `Res_{B/K} 𝔾ₘ`, as a shortcut for instance search. -/
noncomputable instance instBialgebraLaurentPolynomial :
    Bialgebra K (WeilRestriction K B B[T;T⁻¹]) :=
  instBialgebra

/-- The Hopf algebra structure of `Res_{B/K} 𝔾ₘ`, as a shortcut for instance search. -/
noncomputable instance instHopfAlgebraLaurentPolynomial :
    HopfAlgebra K (WeilRestriction K B B[T;T⁻¹]) :=
  instHopfAlgebra

end Instances

/-! ### The character attached to an algebra map -/

section Character

variable {K B Ω : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [CommRing Ω] [Algebra K Ω]

/-- **The character `χ_τ` of `Res_{B/K} 𝔾ₘ` over `Ω`** attached to a `K`-algebra map
`τ : B →ₐ[K] Ω`. It is the image under `τ` of the universal point of `Res_{B/K} 𝔾ₘ`, which is a
unit of `B ⊗[K] Res_{B/K} 𝔾ₘ`. On points it is `b ⊗ r ↦ τ(b) r`, see `apply_algHomCharacter`. -/
noncomputable def algHomCharacter (τ : B →ₐ[K] Ω) :
    GroupLike Ω (Ω ⊗[K] WeilRestriction K B B[T;T⁻¹]) :=
  ⟨τ.toLinearMap.rTensor _
      (multiplicativeGroupPoints K B _ (toConv (AlgHom.id K (WeilRestriction K B B[T;T⁻¹]))) :
        B ⊗[K] WeilRestriction K B B[T;T⁻¹]), by
    have h := isGroupLikeElem_multiplicativeGroupPoints_toConv
      (BialgHom.id K (WeilRestriction K B B[T;T⁻¹]))
    rw [BialgHom.id_toAlgHom] at h
    exact h.rTensor_algHom τ⟩

/-- The character `χ_τ` is the image of the universal point under `τ`. -/
theorem val_algHomCharacter (τ : B →ₐ[K] Ω) :
    (algHomCharacter τ).val = τ.toLinearMap.rTensor _
      (multiplicativeGroupPoints K B _ (toConv (AlgHom.id K (WeilRestriction K B B[T;T⁻¹]))) :
        B ⊗[K] WeilRestriction K B B[T;T⁻¹]) :=
  (rfl)

/-- **The character `χ_τ` on points.** Let `R` be an `Ω`-algebra. At the point of `Res_{B/K} 𝔾ₘ`
over `R` with unit `u` of `B ⊗[K] R`, the character `χ_τ` has the value `(τ ⊗ R)(u)`, where
`τ ⊗ R` sends `b ⊗ r` to `τ(b) r`. -/
theorem apply_algHomCharacter {R : Type*} [CommRing R] [Algebra K R] [Algebra Ω R]
    [IsScalarTower K Ω R] (τ : B →ₐ[K] Ω) (f : WeilRestriction K B B[T;T⁻¹] →ₐ[K] R) :
    f.liftEquiv K Ω _ R (algHomCharacter τ).val =
      Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom K Ω R).comp τ) (AlgHom.id K R)
        (multiplicativeGroupPoints K B R (toConv f) : B ⊗[K] R) := by
  have h := multiplicativeGroupPoints_naturality f
    (toConv (AlgHom.id K (WeilRestriction K B B[T;T⁻¹])))
  rw [ofConv_toConv, AlgHom.comp_id] at h
  rw [val_algHomCharacter, h, Units.coe_map, MonoidHom.coe_ofClass]
  generalize (multiplicativeGroupPoints K B _ (toConv (AlgHom.id K _)) :
    B ⊗[K] WeilRestriction K B B[T;T⁻¹]) = y
  induction y with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b w => simp [Algebra.smul_def]

/-- **Automorphisms of the coefficients permute the characters `χ_τ`**: an automorphism `σ` of `Ω`
over `K` sends `χ_τ` to `χ_{σ ∘ τ}`. -/
@[simp]
theorem smul_algHomCharacter (σ : Ω ≃ₐ[K] Ω) (τ : B →ₐ[K] Ω) :
    σ • algHomCharacter τ = algHomCharacter (σ • τ) := by
  apply GroupLike.val_injective
  rw [ScalarAut.val_smul, val_algHomCharacter, val_algHomCharacter]
  generalize (multiplicativeGroupPoints K B _ (toConv (AlgHom.id K _)) :
    B ⊗[K] WeilRestriction K B B[T;T⁻¹]) = y
  induction y with
  | add y z hy hz => simp only [map_add, ScalarAut.smul_add_tensor, hy, hz]
  | tmul b w => simp [ScalarAut.smul_tmul]

end Character

/-! ### The splitting over a field that splits `B` -/

section Splitting

variable (K B Ω : Type*) [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [Field Ω] [Algebra K Ω] [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]

section Points

variable (R : Type*) [CommRing R] [Algebra K R] [Algebra Ω R] [IsScalarTower K Ω R]

/-- The points of `Res_{B/K} 𝔾ₘ` over an `Ω`-algebra `R` are the families of units of `R` indexed
by the maps `B →ₐ[K] Ω`. -/
private noncomputable def splitPointsEquiv :
    (Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐ[Ω] R) ≃ ((B →ₐ[K] Ω) → Rˣ) :=
  (AlgHom.liftEquiv K Ω _ R).symm.trans <| (WithConv.equiv _).symm.trans <|
    (multiplicativeGroupPoints K B R).toEquiv.trans <|
      ((Units.mapEquiv ((Algebra.TensorProduct.comm K B R).toMulEquiv.trans
        (IsFiniteSplit.tensorProductEquivPiBaseChange K Ω B R).toMulEquiv)).trans
          MulEquiv.piUnits).toEquiv

variable {K B Ω R}

/-- The component at `τ` of a point is the value of the character `χ_τ`. -/
private theorem coe_splitPointsEquiv (g : Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐ[Ω] R)
    (τ : B →ₐ[K] Ω) : (splitPointsEquiv K B Ω R g τ : R) = g (algHomCharacter τ).val := by
  obtain ⟨f, rfl⟩ := (AlgHom.liftEquiv K Ω _ R).surjective g
  have h (y : B ⊗[K] R) : IsFiniteSplit.tensorProductEquivPiBaseChange K Ω B R
      (Algebra.TensorProduct.comm K B R y) τ = Algebra.TensorProduct.productMap
        ((IsScalarTower.toAlgHom K Ω R).comp τ) (AlgHom.id K R) y := by
    induction y with
    | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]
    | tmul b r => simp [mul_comm]
  rw [apply_algHomCharacter, ← h, splitPointsEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  -- both sides evaluate the same splitting; the equivalences unfold by definition
  rfl

end Points

/-- The bialgebra map from the coordinate ring of the split torus with character group `ℤ^ι` that a
family of group-like elements defines. -/
private noncomputable def liftHom {ι S A : Type*} [CommRing S] [CommRing A] [HopfAlgebra S A]
    (χ : ι → GroupLike S A) : MonoidAlgebra S (Multiplicative (ι →₀ ℤ)) →ₐc[S] A :=
  (liftGroupLikeBialgHom (R := S)).comp <| mapDomainBialgHom S <|
    AddMonoidHom.toMultiplicativeLeft <| Finsupp.liftAddHom fun i ↦
      zmultiplesHom (Additive (GroupLike S A)) (Additive.ofMul (χ i))

private theorem liftHom_single {ι S A : Type*} [CommRing S] [CommRing A] [HopfAlgebra S A]
    (χ : ι → GroupLike S A) (i : ι) :
    liftHom χ (single (.ofAdd (.single i 1)) 1) = (χ i).val := by
  simp [liftHom]

/-- The characters `χ_τ` as a map from the coordinate ring of a split torus. -/
private noncomputable def splittingHom :
    MonoidAlgebra Ω (Multiplicative ((B →ₐ[K] Ω) →₀ ℤ)) →ₐc[Ω]
      Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] :=
  liftHom algHomCharacter

variable {K B Ω}

omit [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)] in
private theorem splittingHom_single (τ : B →ₐ[K] Ω) :
    splittingHom K B Ω (single (.ofAdd (.single τ 1)) 1) = (algHomCharacter τ).val :=
  liftHom_single _ τ

/-- Restriction along `splittingHom` identifies the points of `Res_{B/K} 𝔾ₘ` over an `Ω`-algebra
with the points of the split torus. -/
private theorem pointsMulEquiv_comp_splittingHom {R : Type*} [CommRing R] [Algebra K R]
    [Algebra Ω R] [IsScalarTower K Ω R] (g : Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐ[Ω] R) :
    SplitTorus.pointsMulEquiv (toConv (g.comp (splittingHom K B Ω).toAlgHom)) =
      splitPointsEquiv K B Ω R g := by
  ext τ
  rw [SplitTorus.pointsMulEquiv_apply_coe, coe_splitPointsEquiv, ofConv_toConv,
    AlgHom.comp_apply, ← splittingHom_single]
  rfl

private theorem splittingHom_bijective : Function.Bijective (splittingHom K B Ω) := by
  -- the inverse is the point of `Res_{B/K} 𝔾ₘ` over the group algebra that corresponds to the
  -- universal point of the split torus
  obtain ⟨g, hg₀⟩ := (splitPointsEquiv K B Ω
    (MonoidAlgebra Ω (Multiplicative ((B →ₐ[K] Ω) →₀ ℤ)))).surjective
    (SplitTorus.pointsMulEquiv (toConv (AlgHom.id Ω _)))
  have hg : g.comp (splittingHom K B Ω).toAlgHom = AlgHom.id Ω _ := by
    refine toConv_injective (SplitTorus.pointsMulEquiv.injective ?_)
    rw [pointsMulEquiv_comp_splittingHom, hg₀]
  have hg' : (splittingHom K B Ω).toAlgHom.comp g = AlgHom.id Ω _ := by
    apply (splitPointsEquiv K B Ω _).injective
    rw [← pointsMulEquiv_comp_splittingHom, ← pointsMulEquiv_comp_splittingHom, AlgHom.comp_assoc,
      hg, AlgHom.comp_id, AlgHom.id_comp]
  exact ⟨Function.LeftInverse.injective (g := g) fun x ↦ DFunLike.congr_fun hg x,
    Function.RightInverse.surjective (g := g) fun x ↦ DFunLike.congr_fun hg' x⟩

variable (K B Ω)

/-- **The splitting of `Res_{B/K} 𝔾ₘ`.** Over a field `Ω` that splits `B`, the group
`Res_{B/K} 𝔾ₘ` is the split torus whose character group is free on the maps `τ : B →ₐ[K] Ω`. On
coordinate rings the basis element of `τ` corresponds to the character `χ_τ`. -/
noncomputable def multiplicativeGroupSplitting :
    MonoidAlgebra Ω (Multiplicative ((B →ₐ[K] Ω) →₀ ℤ)) ≃ₐc[Ω]
      Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] :=
  -- the named arguments keep elaboration from unfolding the Weil restriction instances
  BialgEquiv.ofBijective (R := Ω) (A := MonoidAlgebra Ω (Multiplicative ((B →ₐ[K] Ω) →₀ ℤ)))
    (B := Ω ⊗[K] WeilRestriction K B B[T;T⁻¹]) (splittingHom K B Ω) splittingHom_bijective

variable {K B Ω}

/-- The splitting of `Res_{B/K} 𝔾ₘ` sends the basis element of `τ` to the character `χ_τ`. -/
@[simp]
theorem multiplicativeGroupSplitting_single (τ : B →ₐ[K] Ω) :
    multiplicativeGroupSplitting K B Ω (single (.ofAdd (.single τ 1)) 1) =
      (algHomCharacter τ).val := by
  rw [multiplicativeGroupSplitting, BialgEquiv.coe_ofBijective, splittingHom_single]

variable (K B Ω)

/-- **The characters of `Res_{B/K} 𝔾ₘ` over a field `Ω` that splits `B`** are the free abelian
group on the maps `τ : B →ₐ[K] Ω`, where `τ` corresponds to the character `χ_τ`. -/
noncomputable def characterEquiv :
    ℤ[B →ₐ[K] Ω] ≃+ Additive (GroupLike Ω (Ω ⊗[K] WeilRestriction K B B[T;T⁻¹])) :=
  coeffAddEquiv.trans <| (AddEquiv.additiveMultiplicative _).symm.trans <| MulEquiv.toAdditive <|
    (TauCeti.MonoidAlgebra.groupLikeEquiv Ω
      (H := Multiplicative ((B →ₐ[K] Ω) →₀ ℤ))).symm.trans
      (multiplicativeGroupSplitting K B Ω).mapGroupLike

variable {K B Ω}

/-- The basis vector `τ` corresponds to the character `χ_τ`. -/
@[simp]
theorem characterEquiv_single_one (τ : B →ₐ[K] Ω) :
    characterEquiv K B Ω (single τ 1) = .ofMul (algHomCharacter τ) := by
  apply Additive.toMul.injective
  apply GroupLike.val_injective
  rw [toMul_ofMul, ← multiplicativeGroupSplitting_single]
  simp [characterEquiv]

private theorem map_zsmul_of_map_add {A : Type*} [AddGroup A] (f : A → A)
    (hf : ∀ a b, f (a + b) = f a + f b) (n : ℤ) (a : A) : f (n • a) = n • f a :=
  map_zsmul (AddMonoidHom.mk' f hf) n a

/-- **The Galois action on the characters is the permutation action.** An automorphism `σ` of `Ω`
over `K` acts on the characters of `Res_{B/K} 𝔾ₘ` over `Ω` through its action `τ ↦ σ ∘ τ` on the
maps `B →ₐ[K] Ω`. -/
theorem characterEquiv_ofMulAction (σ : Ω ≃ₐ[K] Ω) (x : ℤ[B →ₐ[K] Ω]) :
    characterEquiv K B Ω (Representation.ofMulAction ℤ (Ω ≃ₐ[K] Ω) (B →ₐ[K] Ω) σ x) =
      σ • characterEquiv K B Ω x := by
  have hn (τ : B →ₐ[K] Ω) (n : ℤ) : (single τ n : ℤ[B →ₐ[K] Ω]) = n • single τ 1 := by simp
  have hσ (τ : B →ₐ[K] Ω) :
      σ • Additive.ofMul (algHomCharacter τ) = Additive.ofMul (algHomCharacter (σ • τ)) :=
    congrArg Additive.ofMul (smul_algHomCharacter σ τ)
  have hadd (a b : Additive (GroupLike Ω (Ω ⊗[K] WeilRestriction K B B[T;T⁻¹]))) :
      σ • (a + b) = σ • a + σ • b :=
    congrArg Additive.ofMul <| MulDistribMulAction.smul_mul
      (self := ScalarAut.instGroupLikeDistribMulAction) σ a.toMul b.toMul
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, hadd]
  | single τ n =>
    rw [Representation.ofMulAction_single, hn (σ • τ), hn τ, map_zsmul, map_zsmul,
      characterEquiv_single_one, characterEquiv_single_one, ← hσ]
    exact (@map_zsmul_of_map_add (Additive (GroupLike Ω (Ω ⊗[K] WeilRestriction K B B[T;T⁻¹])))
      inferInstance (fun a ↦ σ • a) hadd n (.ofMul (algHomCharacter τ))).symm

end Splitting

/-! ### The Galois module of geometric characters -/

section Geometric

universe u

variable (K B : Type u) [Field K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Algebra.FormallyEtale K B]

/-- **The character lattice of `Res_{B/K} 𝔾ₘ` is a permutation lattice**:
`X^*(Res_{B/K} 𝔾ₘ) = ℤ[Hom_K(B, Kᵃˡ)]` for a finite étale algebra `B` over a field `K`, for example
a finite separable field extension. This is an isomorphism of representations of the absolute
Galois group, which acts on the maps `B →ₐ[K] Kᵃˡ` by postcomposition. It sends the basis vector
`τ` to the character `χ_τ`. -/
noncomputable def geometricCharacterRepresentationEquiv :
    (Representation.ofMulAction ℤ (Field.absoluteGaloisGroup K)
      (B →ₐ[K] AlgebraicClosure K)).Equiv
    (CommHopfAlgCat.geometricCharacterRepresentation
      (.of K (WeilRestriction K B B[T;T⁻¹]))).ρ :=
  .mk (characterEquiv K B (AlgebraicClosure K)).toIntLinearEquiv fun σ ↦ LinearMap.ext fun x ↦
    characterEquiv_ofMulAction (Field.absoluteGaloisGroup.toAlgEquiv σ) x

variable {K B}

/-- The basis vector `τ` corresponds to the character `χ_τ`. -/
@[simp]
theorem geometricCharacterRepresentationEquiv_single_one (τ : B →ₐ[K] AlgebraicClosure K) :
    geometricCharacterRepresentationEquiv K B (single τ 1) = Additive.ofMul (algHomCharacter τ) :=
  characterEquiv_single_one τ

variable (K B)

/-- **`Res_{B/K} 𝔾ₘ` is a torus** for a finite étale algebra `B` over a field `K`. -/
theorem torus_multiplicativeGroup :
    torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K (WeilRestriction K B B[T;T⁻¹])) := by
  have := IsFiniteSplit.finite_algHom K (AlgebraicClosure K) B
  refine (torus_iff_isMulTorsionFree_of_baseChange_iso_coordinateRing
    (SplitTorus.characterGroup (B →ₐ[K] AlgebraicClosure K)) ?_).mpr ?_
  · exact CategoryTheory.ObjectProperty.isoMk _
      (_root_.CommHopfAlgCat.isoMk (multiplicativeGroupSplitting K B (AlgebraicClosure K)))
  · exact inferInstanceAs (IsMulTorsionFree (Multiplicative (_ →₀ ℤ)))

end Geometric

end TauCeti.Algebra.WeilRestriction
