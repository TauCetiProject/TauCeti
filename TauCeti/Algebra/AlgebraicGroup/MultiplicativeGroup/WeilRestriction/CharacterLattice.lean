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
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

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

* `multiplicativeGroupCharacter τ`: the character `χ_τ` of `Res_{B/K} 𝔾ₘ` over `Ω`.
* `apply_multiplicativeGroupCharacter`: the value of `χ_τ` at a point.
* `smul_multiplicativeGroupCharacter`: `σ • χ_τ = χ_{σ • τ}`.
* `multiplicativeGroupSplitting`: the bialgebra isomorphism
  `Ω[ℤ^{Hom_K(B, Ω)}] ≃ₐc[Ω] Ω ⊗[K] Res_{B/K} 𝔾ₘ`, for a field `Ω` that splits `B`.
* `multiplicativeGroupCharacterEquiv`: the additive isomorphism from `ℤ[Hom_K(B, Ω)]` to the
  characters over `Ω`, and `multiplicativeGroupCharacterEquiv_ofMulAction`: it commutes with the
  automorphisms of `Ω` over `K`.
* `multiplicativeGroupGeometricCharacterRepresentationEquiv`:
  **`X^*(Res_{B/K} 𝔾ₘ) = ℤ[Hom_K(B, Kᵃˡ)]`** as representations of the absolute Galois group, for
  `B` finite étale over a field `K`.
* `algHom_ext_multiplicativeGroupCharacter`: an algebra map out of the coordinate ring over a
  commutative ring `Ω` that splits `B` is determined by its values on the characters `χ_τ`.
* `torus_multiplicativeGroup`: for `B` finite étale over a field `K` the group `Res_{B/K} 𝔾ₘ` is a
  torus, and `multiplicativeGroupTorus K B` is this torus.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. II*, Publ. Math. IHÉS 60 (1984),
  §1.5.17, pp. 31–32.
-/

public section

open MonoidAlgebra WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

/-! ### The character attached to an algebra map -/

section Character

variable {K B Ω : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [CommRing Ω] [Algebra K Ω]

/-- **The character `χ_τ` of `Res_{B/K} 𝔾ₘ` over `Ω`** attached to a `K`-algebra map
`τ : B →ₐ[K] Ω`. It is the image under `τ` of the universal point of `Res_{B/K} 𝔾ₘ`, which is a
unit of `B ⊗[K] Res_{B/K} 𝔾ₘ`. On points it is `b ⊗ r ↦ τ(b) r`, see
`apply_multiplicativeGroupCharacter`. -/
noncomputable def multiplicativeGroupCharacter (τ : B →ₐ[K] Ω) :
    GroupLike Ω (Ω ⊗[K] WeilRestriction K B B[T;T⁻¹]) :=
  letI := τ.toRingHom.toAlgebra
  haveI : IsScalarTower K B Ω := .of_algebraMap_eq' τ.comp_algebraMap.symm
  groupLikeScalarTowerHom (k := K) (L := B) (K := Ω)
    ⟨multiplicativeGroupPoints K B _ (toConv (AlgHom.id K (WeilRestriction K B B[T;T⁻¹]))),
      isGroupLikeElem_multiplicativeGroupPoints_toConv
        (BialgHom.id K (WeilRestriction K B B[T;T⁻¹]))⟩

/-- The character `χ_τ` is the image of the universal point under `τ`. -/
theorem val_multiplicativeGroupCharacter (τ : B →ₐ[K] Ω) :
    (multiplicativeGroupCharacter τ).val = Algebra.TensorProduct.map τ (AlgHom.id K _)
      (multiplicativeGroupPoints K B _ (toConv (AlgHom.id K (WeilRestriction K B B[T;T⁻¹]))) :
        B ⊗[K] WeilRestriction K B B[T;T⁻¹]) := by
  let _ : Algebra B Ω := τ.toRingHom.toAlgebra
  have : IsScalarTower K B Ω := .of_algebraMap_eq' τ.comp_algebraMap.symm
  have hτ : IsScalarTower.toAlgHom K B Ω = τ := AlgHom.ext fun _ ↦ rfl
  rw [multiplicativeGroupCharacter, val_groupLikeScalarTowerHom, hτ]

/-- **The character `χ_τ` on points.** Let `R` be an `Ω`-algebra. At the point of `Res_{B/K} 𝔾ₘ`
over `R` with unit `u` of `B ⊗[K] R`, the character `χ_τ` has the value `(τ ⊗ R)(u)`, where
`τ ⊗ R` sends `b ⊗ r` to `τ(b) r`. -/
theorem apply_multiplicativeGroupCharacter {R : Type*} [CommRing R] [Algebra K R] [Algebra Ω R]
    [IsScalarTower K Ω R] (τ : B →ₐ[K] Ω) (f : WeilRestriction K B B[T;T⁻¹] →ₐ[K] R) :
    f.liftEquiv K Ω _ R (multiplicativeGroupCharacter τ).val =
      Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom K Ω R).comp τ) (AlgHom.id K R)
        (multiplicativeGroupPoints K B R (toConv f) : B ⊗[K] R) := by
  have h := multiplicativeGroupPoints_naturality f
    (toConv (AlgHom.id K (WeilRestriction K B B[T;T⁻¹])))
  rw [ofConv_toConv, AlgHom.comp_id] at h
  rw [val_multiplicativeGroupCharacter, h, Units.coe_map, MonoidHom.coe_ofClass]
  generalize (multiplicativeGroupPoints K B _ (toConv (AlgHom.id K _)) :
    B ⊗[K] WeilRestriction K B B[T;T⁻¹]) = y
  induction y with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b w => simp [Algebra.smul_def]

/-- **Automorphisms of the coefficients permute the characters `χ_τ`**: an automorphism `σ` of `Ω`
over `K` sends `χ_τ` to `χ_{σ ∘ τ}`. -/
@[simp]
theorem smul_multiplicativeGroupCharacter (σ : Ω ≃ₐ[K] Ω) (τ : B →ₐ[K] Ω) :
    σ • multiplicativeGroupCharacter τ = multiplicativeGroupCharacter (σ • τ) := by
  apply GroupLike.val_injective
  rw [ScalarAut.val_smul, val_multiplicativeGroupCharacter, val_multiplicativeGroupCharacter]
  generalize (multiplicativeGroupPoints K B _ (toConv (AlgHom.id K _)) :
    B ⊗[K] WeilRestriction K B B[T;T⁻¹]) = y
  induction y with
  | add y z hy hz => simp only [map_add, ScalarAut.smul_add_tensor, hy, hz]
  | tmul b w => simp [ScalarAut.smul_tmul]

end Character

/-! ### Algebra maps are determined by the characters -/

section Ext

variable {K B Ω : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [CommRing Ω] [Algebra K Ω]

/-- The map `B → Ω` that is the `i`-th coordinate of a splitting `e` of `Ω ⊗[K] B`. -/
private noncomputable def coordAlgHom {n : ℕ} (e : Ω ⊗[K] B ≃ₐ[Ω] Fin n → Ω) (i : Fin n) :
    B →ₐ[K] Ω :=
  (((Pi.evalAlgHom Ω _ i).comp e.toAlgHom).restrictScalars K).comp
    Algebra.TensorProduct.includeRight

omit [Module.Finite K B] [Module.Projective K B] in
/-- The maps `b ⊗ r ↦ τ(b) r`, for `τ` the coordinates of a splitting, identify `B ⊗[K] R` with a
power of `R`. -/
private theorem bijective_productMap_coordAlgHom {n : ℕ} (e : Ω ⊗[K] B ≃ₐ[Ω] Fin n → Ω)
    (R : Type*) [CommRing R] [Algebra K R] [Algebra Ω R] [IsScalarTower K Ω R] :
    Function.Bijective fun (y : B ⊗[K] R) (i : Fin n) ↦
      Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom K Ω R).comp (coordAlgHom e i))
        (AlgHom.id K R) y := by
  let Θ : B ⊗[K] R ≃ₐ[K] (Fin n → R) := (Algebra.TensorProduct.comm K B R).trans <|
    ((Algebra.TensorProduct.cancelBaseChange K Ω Ω R B).symm.trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl e).trans
        (Algebra.TensorProduct.piScalarRight Ω Ω R (Fin n))).restrictScalars K
  convert Θ.bijective using 1
  funext y i
  refine DFunLike.congr_fun (?_ : _ = (Pi.evalAlgHom K _ i).comp Θ.toAlgHom) y
  ext x <;> simp [Θ, coordAlgHom, Algebra.smul_def, ← Algebra.TensorProduct.one_def]

/-- Two points over a commutative `Ω`-algebra with the same values on the characters of the
coordinates of a splitting are equal. -/
private theorem algHom_ext_coordAlgHom {n : ℕ} (e : Ω ⊗[K] B ≃ₐ[Ω] Fin n → Ω)
    {R : Type*} [CommRing R] [Algebra Ω R] {f g : Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐ[Ω] R}
    (h : ∀ i, f (multiplicativeGroupCharacter (coordAlgHom e i)).val =
      g (multiplicativeGroupCharacter (coordAlgHom e i)).val) : f = g := by
  let := Algebra.compHom R (algebraMap K Ω)
  have : IsScalarTower K Ω R := .of_algebraMap_eq' rfl
  obtain ⟨f, rfl⟩ := (AlgHom.liftEquiv K Ω _ R).surjective f
  obtain ⟨g, rfl⟩ := (AlgHom.liftEquiv K Ω _ R).surjective g
  congr 1
  refine toConv_injective <| (multiplicativeGroupPoints K B R).injective <| Units.ext <|
    (bijective_productMap_coordAlgHom e R).injective <| funext fun i ↦ ?_
  simpa only [apply_multiplicativeGroupCharacter] using h i

/-- Any units of a commutative `Ω`-algebra are the values of a point on the characters of the
coordinates of a splitting. -/
private theorem exists_algHom_apply_coordAlgHom {n : ℕ} (e : Ω ⊗[K] B ≃ₐ[Ω] Fin n → Ω)
    {R : Type*} [CommRing R] [Algebra Ω R] (c : Fin n → Rˣ) :
    ∃ p : Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐ[Ω] R,
      ∀ i, p (multiplicativeGroupCharacter (coordAlgHom e i)).val = c i := by
  let := Algebra.compHom R (algebraMap K Ω)
  have : IsScalarTower K Ω R := .of_algebraMap_eq' rfl
  have hb := bijective_productMap_coordAlgHom e R
  obtain ⟨y, hy⟩ := hb.surjective fun i ↦ (c i : R)
  obtain ⟨z, hz⟩ := hb.surjective fun i ↦ ((c i)⁻¹ : Rˣ)
  have hyz : y * z = 1 := hb.injective <| funext fun i ↦ by
    simp only [map_mul, congr_fun hy i, congr_fun hz i, Units.mul_inv, map_one]
  refine ⟨AlgHom.liftEquiv K Ω _ R ((multiplicativeGroupPoints K B R).symm
    ⟨y, z, hyz, (mul_comm _ _).trans hyz⟩).ofConv, fun i ↦ ?_⟩
  rw [apply_multiplicativeGroupCharacter, toConv_ofConv, MulEquiv.apply_symm_apply]
  exact congr_fun hy i

/-- **An algebra map out of the coordinate ring of `Res_{B/K} 𝔾ₘ` over `Ω` is determined by its
values on the characters `χ_τ`**, for a commutative ring `Ω` that splits `B`. -/
theorem algHom_ext_multiplicativeGroupCharacter [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]
    {R : Type*} [Semiring R] [Algebra Ω R]
    {f g : Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐ[Ω] R}
    (h : ∀ τ : B →ₐ[K] Ω, f (multiplicativeGroupCharacter τ).val =
      g (multiplicativeGroupCharacter τ).val) : f = g := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun Ω (Ω ⊗[K] B)
  -- the characters `χ_τ` are units of the equalizer of `f` and `g`
  let χ (i : Fin n) := multiplicativeGroupCharacter (coordAlgHom e i)
  have hmul (i) : (χ i).val * (χ i)⁻¹.val = 1 := congrArg GroupLike.val (mul_inv_cancel (χ i))
  have hinv (i) : f (χ i)⁻¹.val = g (χ i)⁻¹.val :=
    left_inv_eq_right_inv (a := f (χ i).val)
      (by rw [← map_mul, mul_comm, hmul, map_one]) (by rw [h, ← map_mul, hmul, map_one])
  let c (i : Fin n) : (AlgHom.equalizer f g)ˣ :=
    ⟨⟨(χ i).val, h _⟩, ⟨(χ i)⁻¹.val, hinv i⟩, Subtype.ext (hmul i),
      Subtype.ext ((mul_comm _ _).trans (hmul i))⟩
  -- so the identity factors through the equalizer
  obtain ⟨p, hp⟩ := exists_algHom_apply_coordAlgHom e c
  have hid : (AlgHom.equalizer f g).val.comp p = AlgHom.id Ω _ :=
    algHom_ext_coordAlgHom e fun i ↦ congrArg Subtype.val (hp i)
  ext1 x
  have hx := (p x).property
  rwa [AlgHom.mem_equalizer, show (p x : _) = x from DFunLike.congr_fun hid x] at hx

end Ext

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
    (τ : B →ₐ[K] Ω) :
    (splitPointsEquiv K B Ω R g τ : R) = g (multiplicativeGroupCharacter τ).val := by
  obtain ⟨f, rfl⟩ := (AlgHom.liftEquiv K Ω _ R).surjective g
  rw [apply_multiplicativeGroupCharacter,
    ← IsFiniteSplit.tensorProductEquivPiBaseChange_comm_apply, splitPointsEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  simp only [Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    MulEquiv.val_piUnits_apply, Units.coe_mapEquiv, MulEquiv.trans_apply,
    WithConv.symm_equiv_apply]
  -- what remains is that `AlgEquiv.toMulEquiv` acts as the algebra equivalence
  rfl

end Points

/-- The characters `χ_τ` as a map from the coordinate ring of a split torus. -/
private noncomputable def splittingHom :
    MonoidAlgebra Ω (Multiplicative ((B →ₐ[K] Ω) →₀ ℤ)) →ₐc[Ω]
      Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] :=
  SplitTorus.liftGroupLike multiplicativeGroupCharacter

variable {K B Ω}

omit [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)] in
private theorem splittingHom_single_one (m : (B →ₐ[K] Ω) →₀ ℤ) :
    splittingHom K B Ω (single (.ofAdd m) 1) =
      (m.prod fun τ n ↦ multiplicativeGroupCharacter τ ^ n).val :=
  SplitTorus.liftGroupLike_single_one _ m

/-- Restriction along `splittingHom` identifies the points of `Res_{B/K} 𝔾ₘ` over an `Ω`-algebra
with the points of the split torus. -/
private theorem pointsMulEquiv_comp_splittingHom {R : Type*} [CommRing R] [Algebra K R]
    [Algebra Ω R] [IsScalarTower K Ω R] (g : Ω ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐ[Ω] R) :
    SplitTorus.pointsMulEquiv (toConv (g.comp (splittingHom K B Ω).toAlgHom)) =
      splitPointsEquiv K B Ω R g := by
  ext τ
  rw [SplitTorus.pointsMulEquiv_apply_coe, coe_splitPointsEquiv, ofConv_toConv,
    AlgHom.comp_apply, BialgHom.coe_toAlgHom, splittingHom_single_one,
    Finsupp.prod_single_index (zpow_zero _), zpow_one]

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
  refine ⟨Function.LeftInverse.injective (g := g) fun x ↦ ?_,
    Function.RightInverse.surjective (g := g) fun x ↦ ?_⟩
  · simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgHom.id_apply] using
      DFunLike.congr_fun hg x
  · simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgHom.id_apply] using
      DFunLike.congr_fun hg' x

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

/-- The splitting of `Res_{B/K} 𝔾ₘ` sends the basis element of `m` to the product of the powers
`χ_τ ^ m τ`. -/
@[simp]
theorem multiplicativeGroupSplitting_single_one (m : (B →ₐ[K] Ω) →₀ ℤ) :
    multiplicativeGroupSplitting K B Ω (single (.ofAdd m) 1) =
      (m.prod fun τ n ↦ multiplicativeGroupCharacter τ ^ n).val := by
  rw [multiplicativeGroupSplitting, BialgEquiv.coe_ofBijective, splittingHom_single_one]

/-- The inverse of the splitting of `Res_{B/K} 𝔾ₘ` sends the character `χ_τ` to the basis element
of `τ`. -/
@[simp]
theorem multiplicativeGroupSplitting_symm_val (τ : B →ₐ[K] Ω) :
    (multiplicativeGroupSplitting K B Ω).symm (multiplicativeGroupCharacter τ).val =
      single (.ofAdd (.single τ 1)) 1 := by
  apply EquivLike.injective (multiplicativeGroupSplitting K B Ω)
  rw [BialgEquiv.apply_symm_apply, multiplicativeGroupSplitting_single_one,
    Finsupp.prod_single_index (zpow_zero _), zpow_one]

variable (K B Ω)

/-- **The characters of `Res_{B/K} 𝔾ₘ` over a field `Ω` that splits `B`** are the free abelian
group on the maps `τ : B →ₐ[K] Ω`, where `τ` corresponds to the character `χ_τ`. -/
noncomputable def multiplicativeGroupCharacterEquiv :
    ℤ[B →ₐ[K] Ω] ≃+ Additive (GroupLike Ω (Ω ⊗[K] WeilRestriction K B B[T;T⁻¹])) :=
  coeffAddEquiv.trans <| (AddEquiv.additiveMultiplicative _).symm.trans <| MulEquiv.toAdditive <|
    (TauCeti.MonoidAlgebra.groupLikeEquiv Ω
      (H := Multiplicative ((B →ₐ[K] Ω) →₀ ℤ))).symm.trans
      (multiplicativeGroupSplitting K B Ω).mapGroupLike

variable {K B Ω}

/-- The vector `n τ` corresponds to the power `χ_τ ^ n`, written additively. -/
@[simp]
theorem multiplicativeGroupCharacterEquiv_single (τ : B →ₐ[K] Ω) (n : ℤ) :
    multiplicativeGroupCharacterEquiv K B Ω (single τ n) =
      n • .ofMul (multiplicativeGroupCharacter τ) := by
  apply Additive.toMul.injective
  apply GroupLike.val_injective
  simp [multiplicativeGroupCharacterEquiv]

/-- The character `χ_τ` corresponds to the basis vector `τ`. -/
@[simp]
theorem multiplicativeGroupCharacterEquiv_symm_ofMul (τ : B →ₐ[K] Ω) :
    (multiplicativeGroupCharacterEquiv K B Ω).symm (.ofMul (multiplicativeGroupCharacter τ)) =
      single τ 1 := by
  rw [AddEquiv.symm_apply_eq, multiplicativeGroupCharacterEquiv_single, one_zsmul]

/-- **The Galois action on the characters is the permutation action.** An automorphism `σ` of `Ω`
over `K` acts on the characters of `Res_{B/K} 𝔾ₘ` over `Ω` through its action `τ ↦ σ ∘ τ` on the
maps `B →ₐ[K] Ω`. -/
theorem multiplicativeGroupCharacterEquiv_ofMulAction (σ : Ω ≃ₐ[K] Ω) (x : ℤ[B →ₐ[K] Ω]) :
    multiplicativeGroupCharacterEquiv K B Ω
        (Representation.ofMulAction ℤ (Ω ≃ₐ[K] Ω) (B →ₐ[K] Ω) σ x) =
      σ • multiplicativeGroupCharacterEquiv K B Ω x := by
  -- `f` is the action of `σ` as a homomorphism. The multiplicative action is given by name, because
  -- instance search does not find it for the group-like elements of a Weil restriction.
  let f : Additive (GroupLike Ω (Ω ⊗[K] WeilRestriction K B B[T;T⁻¹])) →+
      Additive (GroupLike Ω (Ω ⊗[K] WeilRestriction K B B[T;T⁻¹])) :=
    (@MulDistribMulAction.toMonoidHom _ _ _ _ ScalarAut.instGroupLikeDistribMulAction σ).toAdditive
  have hf (τ : B →ₐ[K] Ω) : f (.ofMul (multiplicativeGroupCharacter τ)) =
      .ofMul (multiplicativeGroupCharacter (σ • τ)) :=
    congrArg Additive.ofMul (smul_multiplicativeGroupCharacter σ τ)
  change _ = f _
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single τ n =>
    rw [Representation.ofMulAction_single, multiplicativeGroupCharacterEquiv_single,
      multiplicativeGroupCharacterEquiv_single, ← hf]
    exact (map_zsmul f n _).symm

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
noncomputable def multiplicativeGroupGeometricCharacterRepresentationEquiv :
    (Representation.ofMulAction ℤ (Field.absoluteGaloisGroup K)
      (B →ₐ[K] AlgebraicClosure K)).Equiv
    (CommHopfAlgCat.geometricCharacterRepresentation
      (.of K (WeilRestriction K B B[T;T⁻¹]))).ρ :=
  .mk (multiplicativeGroupCharacterEquiv K B (AlgebraicClosure K)).toIntLinearEquiv fun σ ↦
    LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      refine Eq.trans ?_
        (CommHopfAlgCat.ofMulDistribMulAction_geometricCharacterGroup_apply_apply
        (.of K (WeilRestriction K B B[T;T⁻¹])) σ
        (multiplicativeGroupCharacterEquiv K B (AlgebraicClosure K) x)).symm
      -- the action of `Field.absoluteGaloisGroup K` on the characters is defined by unfolding this
      -- group to `Kᵃˡ ≃ₐ[K] Kᵃˡ`; there is no rewrite lemma for this step
      exact multiplicativeGroupCharacterEquiv_ofMulAction (Field.absoluteGaloisGroup.toAlgEquiv σ) x

variable {K B}

/-- The vector `n τ` corresponds to the power `χ_τ ^ n`, written additively. -/
@[simp]
theorem multiplicativeGroupGeometricCharacterRepresentationEquiv_single
    (τ : B →ₐ[K] AlgebraicClosure K) (n : ℤ) :
    multiplicativeGroupGeometricCharacterRepresentationEquiv K B (single τ n) =
      n • Additive.ofMul (multiplicativeGroupCharacter τ) :=
  multiplicativeGroupCharacterEquiv_single τ n

/-- The character `χ_τ` corresponds to the basis vector `τ`. -/
@[simp]
theorem multiplicativeGroupGeometricCharacterRepresentationEquiv_symm_ofMul
    (τ : B →ₐ[K] AlgebraicClosure K) :
    (multiplicativeGroupGeometricCharacterRepresentationEquiv K B).symm
      (Additive.ofMul (multiplicativeGroupCharacter τ)) = single τ 1 :=
  multiplicativeGroupCharacterEquiv_symm_ofMul τ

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

/-- **The torus `Res_{B/K} 𝔾ₘ`** of a finite étale algebra `B` over a field `K`. -/
noncomputable abbrev multiplicativeGroupTorus : TorusCommHopfAlgCat K :=
  ⟨.of K (WeilRestriction K B B[T;T⁻¹]), torus_multiplicativeGroup K B⟩

end Geometric

end TauCeti.Algebra.WeilRestriction
