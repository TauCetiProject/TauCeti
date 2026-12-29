/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicCocycle.Commutative
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Pairing
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.KottwitzSet.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.GaloisPoints
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.RealTorus

/-!
# Kottwitz's set `B(F, T)` of a torus over an archimedean local field

Let `T = Spec H` be a torus over `F = ℝ` or `F = ℂ`. For this file this means a commutative affine
group over `F` such that the group-like elements span `ℂ ⊗[F] H` and the group `X` that they form,
the group of characters of `T` over `ℂ`, is free abelian; `T` need not be of finite type. Let
`X_* = Hom(X, ℤ)` be the group of cocharacters over `ℂ`. The set `B(F, T)` is a commutative group,
because `T` is commutative. This file proves Kottwitz's isomorphism of `B(F, T)` with the
coinvariants of `Gal(ℂ/F)` on `X_*`.

## Real tori

Let `σ` be complex conjugation. A cocharacter `μ` defines the algebraic 1-cocycle `(ν, x)` of the
Weil group of `ℝ` in `T(ℂ)` with `ν = μ + σ μ` and `x(j) = μ(-1)`. The map which sends the class of
`μ` in the coinvariants to the class of this cocycle is an isomorphism of groups, and it is natural
in `T`.

The Newton point of the class that corresponds to `μ` is `μ + σ μ`. For every commutative group `T`,
the classes which come from `H¹(Gal(ℂ/ℝ), T(ℂ))` are the classes of finite order
(`TauCeti.AlgebraicH1.range_ofNonabelianH1Hom_eq_torsion`). This gives an isomorphism of
`H¹(Gal(ℂ/ℝ), T(ℂ))` with the torsion subgroup of the coinvariants.

There are two extreme cases.

* If `σ` acts trivially on `X`, as for `T = 𝔾ₘ`, then `B(ℝ, T)` is in bijection with `X_*`, and the
  Newton points are the cocharacters `2 μ`. So for `𝔾ₘ` only the cocharacters `z ↦ z ^ m` with `m`
  even are Newton points.
* If `σ` acts on `X` by inversion, as for the circle group `U(1)`, then all Newton points vanish,
  `B(ℝ, T)` is equal to `H¹(Gal(ℂ/ℝ), T(ℂ))`, and it is isomorphic to `X_* / 2 X_*`. So the Newton
  point does not determine the class.

## Complex tori

For `F = ℂ` the Galois group is trivial, and `B(ℂ, T)` is isomorphic to `X_*` by the Newton map.

## Main definitions

* `TauCeti.ClassFieldTheory.WeilGroupReal.torusCocycle`: the algebraic 1-cocycle of a cocharacter.
* `TauCeti.ClassFieldTheory.WeilGroupReal.torusKottwitzMulEquiv`: the isomorphism of `B(ℝ, T)` with
  the coinvariants of `σ` on `X_*`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.torusNewtonPoint`: the Newton point of a class in
  `B(ℝ, T)`, as a homomorphism to `X_*`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.torusNonabelianH1MulEquiv`: the isomorphism of
  `H¹(Gal(ℂ/ℝ), T(ℂ))` with the torsion of the coinvariants.
* `TauCeti.ClassFieldTheory.WeilGroupReal.torusKottwitzMulEquivOfSMulEqInv`: the isomorphism of
  `B(ℝ, T)` with `X_* / 2 X_*` if `σ` acts by inversion.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.torusKottwitzMulEquiv`: the isomorphism of `B(ℂ, T)`
  with `X_*`.

## Main results

* `TauCeti.ClassFieldTheory.WeilGroupReal.torusKottwitzMulEquiv_map`: naturality in `T`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.torusNewtonPoint_torusKottwitzMulEquiv_symm_ofAdd_mk`: the
  Newton point of the class that corresponds to `μ` is `μ + σ μ`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.mk_torusCocycle_bijective_of_smul_eq`: if `σ` acts
  trivially on `X`, then `B(ℝ, T)` is in bijection with `X_*`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.ofNonabelianH1_bijective_of_smul_eq_inv`: if `σ` acts
  on `X` by inversion, then `B(ℝ, T)` is `H¹(Gal(ℂ/ℝ), T(ℂ))`.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), (1.3) and §1.3.3.
-/

public section

open Complex Representation TauCeti.GaloisPoints TauCeti.MultiplicativeType WithConv
open scoped TensorProduct

namespace TauCeti.ClassFieldTheory

namespace WeilGroupReal

section Defs

variable {H : Type*} [CommRing H] [HopfAlgebra ℝ H] (hsplit : SplitsOver ℝ ℂ H)

/-! ### The algebraic 1-cocycle of a cocharacter -/

/-- **The algebraic 1-cocycle of a cocharacter** `μ` of a real torus: the pair `(ν, x)` with Newton
point `ν = μ + σ μ`, where `σ` is complex conjugation, and with `x(j) = μ(-1)`. -/
noncomputable def torusCocycle (μ : CocharacterGroup ℝ ℂ H) : AlgebraicCocycle extension H :=
  algebraicCocycleOfJ
    ((cocharacterOfBialgHomEquiv ℂ hsplit).symm (μ + cocharacterAut H conjAe μ))
    (equiv ℝ H ℂ (pointOfCocharacter hsplit (-1) (.ofAdd μ)))
    (by
      rw [smul_equiv_pointOfCocharacter, Units.map_neg_one,
        ofCocharacter_eq_equiv_pointOfCocharacter hsplit,
        cocharacterOfBialgHom_cocharacterOfBialgHomEquiv_symm, ofAdd_add, map_mul, map_mul])
    (by
      have := hsplit.isCocomm
      rw [smul_cocharacter_eq_self_of_isCocomm]
      apply cocharacterOfBialgHom_injective hsplit
      rw [cocharacterOfBialgHom_scalarConjCocharacter,
        cocharacterOfBialgHom_cocharacterOfBialgHomEquiv_symm, map_add,
        cocharacterAut_conjAe_conjAe, add_comm])

/-- The Newton point of the algebraic 1-cocycle of `μ` is `μ + σ μ`. -/
@[simp]
theorem newtonPoint_torusCocycle (μ : CocharacterGroup ℝ ℂ H) :
    (torusCocycle hsplit μ).newtonPoint =
      (cocharacterOfBialgHomEquiv ℂ hsplit).symm (μ + cocharacterAut H conjAe μ) :=
  newtonPoint_algebraicCocycleOfJ ..

/-- The value at `j` of the algebraic 1-cocycle of `μ` is `μ(-1)`. -/
@[simp]
theorem torusCocycle_apply_j (μ : CocharacterGroup ℝ ℂ H) :
    (torusCocycle hsplit μ).toCrossedCocycle j =
      equiv ℝ H ℂ (pointOfCocharacter hsplit (-1) (.ofAdd μ)) :=
  algebraicCocycleOfJ_apply_j ..

/-- A morphism `φ : H →ₐc[ℝ] H'` of coordinate rings, that is, a homomorphism of real tori from
`Spec H'` to `Spec H`, carries the algebraic 1-cocycle of a cocharacter to that of its image. -/
theorem torusCocycle_map {H' : Type*} [CommRing H'] [HopfAlgebra ℝ H']
    (hsplit' : SplitsOver ℝ ℂ H') (φ : H →ₐc[ℝ] H') (μ : CocharacterGroup ℝ ℂ H') :
    (torusCocycle hsplit' μ).map φ = torusCocycle hsplit (cocharacterMap ℂ φ μ) := by
  refine algebraicCocycle_ext_j (cocharacterOfBialgHom_injective hsplit (by simp)) ?_
  rw [AlgebraicCocycle.toCrossedCocycle_map_apply, torusCocycle_apply_j, torusCocycle_apply_j,
    GaloisPoints.map_equiv, mapDomain_pointOfCocharacter hsplit hsplit']

section Free

variable [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))]

/-- **Every class in `B(ℝ, T)` is the class of the algebraic 1-cocycle of a cocharacter.** -/
theorem mk_torusCocycle_surjective :
    Function.Surjective fun μ ↦ (AlgebraicH1.mk (torusCocycle hsplit μ) : KottwitzSet H) := by
  have := hsplit.isCocomm
  intro x
  obtain ⟨b, rfl⟩ := AlgebraicH1.mk_surjective x
  have hJ := algebraicCocycle_apply_j_mul_conj_smul_apply_j b
  obtain ⟨J, hJ'⟩ := (equiv ℝ H ℂ).surjective (b.toCrossedCocycle j)
  rw [← hJ', smul_equiv, ofCocharacter_eq_equiv_pointOfCocharacter hsplit, ← map_mul,
    EmbeddingLike.apply_eq_iff_eq] at hJ
  obtain ⟨μ, g, hν, hg⟩ := exists_eq_mul_pointOfCocharacter_neg_one_mul_inv hsplit
    (ν := cocharacterOfBialgHom ℂ b.newtonPoint)
    (by rw [← cocharacterOfBialgHom_scalarConjCocharacter, b.scalarConjCocharacter_newtonPoint])
    hJ
  refine ⟨μ, kottwitzSet_mk_eq_mk_iff.mpr ⟨equiv ℝ H ℂ g, ?_, ?_⟩⟩
  · rw [smul_cocharacter_eq_self_of_isCocomm, newtonPoint_torusCocycle, ← hν,
      Equiv.symm_apply_eq, cocharacterOfBialgHomEquiv_apply]
  · rw [torusCocycle_apply_j, ← hJ', hg, smul_equiv, ← map_mul, ← map_inv, ← map_mul]

/-- The algebraic 1-cocycles of two cocharacters have the same class exactly when the cocharacters
have the same class in the coinvariants of complex conjugation. -/
theorem mk_torusCocycle_eq_mk_torusCocycle_iff {μ μ' : CocharacterGroup ℝ ℂ H} :
    (AlgebraicH1.mk (torusCocycle hsplit μ) : KottwitzSet H) =
        AlgebraicH1.mk (torusCocycle hsplit μ') ↔
      Coinvariants.mk (cocharacterAut H conjAe).zpowersRepresentation μ =
        Coinvariants.mk (cocharacterAut H conjAe).zpowersRepresentation μ' := by
  have := hsplit.isCocomm
  have h : (∃ c, c + μ' - cocharacterAut H conjAe c = μ) ↔
      ∃ l, μ - μ' = l - cocharacterAut H conjAe l :=
    exists_congr fun c ↦
      ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← sub_add_cancel μ μ', h]; abel⟩
  rw [eq_comm, kottwitzSet_mk_eq_mk_iff, eq_comm (a := Coinvariants.mk _ μ),
    AddEquiv.zpowersRepresentation_mk_eq_mk_iff, h, exists_eq_sub_cocharacterAut_iff hsplit]
  simp only [smul_cocharacter_eq_self_of_isCocomm, newtonPoint_torusCocycle,
    torusCocycle_apply_j, exists_and_left, EmbeddingLike.apply_eq_iff_eq]
  refine and_congr eq_comm ?_
  rw [(equiv ℝ H ℂ).surjective.exists]
  refine exists_congr fun g ↦ ?_
  rw [smul_equiv, ← map_mul, ← map_inv, ← map_mul, EmbeddingLike.apply_eq_iff_eq, eq_comm]

end Free

variable [Coalgebra.IsCocomm ℝ H]

/-- The algebraic 1-cocycle of a cocharacter, as a homomorphism from the cocharacters to the group
of algebraic 1-cocycles. -/
noncomputable def torusCocycleHom :
    Multiplicative (CocharacterGroup ℝ ℂ H) →* AlgebraicCocycle extension H :=
  .mk' (fun μ ↦ torusCocycle hsplit μ.toAdd) fun μ μ' ↦ algebraicCocycle_ext_j
    (cocharacterOfBialgHom_injective hsplit (by simp; abel)) (by simp [ofAdd_add])

@[simp]
theorem torusCocycleHom_apply (μ : Multiplicative (CocharacterGroup ℝ ℂ H)) :
    torusCocycleHom hsplit μ = torusCocycle hsplit μ.toAdd :=
  (rfl)

/-- The class of `torusCocycle hsplit μ`, as a homomorphism in `μ`. -/
private noncomputable def torusClassHom :
    Multiplicative (CocharacterGroup ℝ ℂ H) →* KottwitzSet H :=
  (AlgebraicH1.mkHom extension H).comp (torusCocycleHom hsplit)

private theorem torusClassHom_apply (μ : Multiplicative (CocharacterGroup ℝ ℂ H)) :
    torusClassHom hsplit μ = .mk (torusCocycle hsplit μ.toAdd) := by
  simp [torusClassHom]

variable [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))]

private theorem torusClassHom_surjective : Function.Surjective (torusClassHom hsplit) := fun x ↦
  have ⟨μ, hμ⟩ := mk_torusCocycle_surjective hsplit x
  ⟨.ofAdd μ, (torusClassHom_apply hsplit _).trans hμ⟩

private theorem ker_torusClassHom : (torusClassHom hsplit).ker =
    ((MonoidHom.id _).toCoinvariants (cocharacterAut H conjAe)).ker := by
  ext μ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← map_one (torusClassHom hsplit), torusClassHom_apply,
    torusClassHom_apply, mk_torusCocycle_eq_mk_torusCocycle_iff, toAdd_one, map_zero,
    ← toAdd_eq_zero, MonoidHom.toAdd_toCoinvariants_apply, MonoidHom.id_apply]

/-! ### The isomorphism -/

/-- **Kottwitz's isomorphism for a real torus.** Let `T = Spec H` be a commutative affine group over
`ℝ` whose characters over `ℂ` span `ℂ ⊗[ℝ] H` and form a free abelian group `X`. Then `B(ℝ, T)` is
isomorphic to the coinvariants of complex conjugation on the group `Hom(X, ℤ)` of cocharacters. The
class of the algebraic 1-cocycle `torusCocycle hsplit μ` goes to the class of `μ`. -/
noncomputable def torusKottwitzMulEquiv : KottwitzSet H ≃*
    Multiplicative (cocharacterAut H conjAe).zpowersRepresentation.Coinvariants :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (torusClassHom_surjective hsplit)).symm.trans <|
    (QuotientGroup.quotientMulEquivOfEq (ker_torusClassHom hsplit)).trans <|
      QuotientGroup.quotientKerEquivOfSurjective _
        (MonoidHom.toCoinvariants_surjective Function.surjective_id)

/-- The class of the algebraic 1-cocycle of `μ` goes to the class of `μ` in the coinvariants. -/
@[simp]
theorem torusKottwitzMulEquiv_mk_torusCocycle (μ : CocharacterGroup ℝ ℂ H) :
    torusKottwitzMulEquiv hsplit (.mk (torusCocycle hsplit μ)) =
      .ofAdd (Coinvariants.mk (cocharacterAut H conjAe).zpowersRepresentation μ) := by
  rw [torusKottwitzMulEquiv, MulEquiv.trans_apply, ← toAdd_ofAdd μ, ← torusClassHom_apply]
  have h : (QuotientGroup.quotientKerEquivOfSurjective _ (torusClassHom_surjective hsplit)).symm
      (torusClassHom hsplit (.ofAdd μ)) = QuotientGroup.mk (.ofAdd μ) :=
    (MulEquiv.symm_apply_eq _).mpr rfl
  rw [h]
  exact Multiplicative.toAdd.injective (MonoidHom.toAdd_toCoinvariants_apply ..)

/-- The class in `B(ℝ, T)` that corresponds to the class of `μ` in the coinvariants is that of the
algebraic 1-cocycle of `μ`. -/
@[simp]
theorem torusKottwitzMulEquiv_symm_ofAdd_mk (μ : CocharacterGroup ℝ ℂ H) :
    (torusKottwitzMulEquiv hsplit).symm
        (.ofAdd (Coinvariants.mk (cocharacterAut H conjAe).zpowersRepresentation μ)) =
      .mk (torusCocycle hsplit μ) := by
  rw [MulEquiv.symm_apply_eq, torusKottwitzMulEquiv_mk_torusCocycle]

/-- **Naturality of Kottwitz's isomorphism.** For a morphism `φ : H →ₐc[ℝ] H'` of coordinate rings,
the isomorphisms carry the map `B(ℝ, Spec H') → B(ℝ, Spec H)` to the map on coinvariants induced by
the map on cocharacters. -/
theorem torusKottwitzMulEquiv_map {H' : Type*} [CommRing H'] [HopfAlgebra ℝ H']
    [Coalgebra.IsCocomm ℝ H'] [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H'))]
    (hsplit' : SplitsOver ℝ ℂ H') (φ : H →ₐc[ℝ] H') (x : KottwitzSet H') :
    torusKottwitzMulEquiv hsplit (x.map φ) =
      (cocharacterCoinvariantsMap φ conjAe).toMultiplicative (torusKottwitzMulEquiv hsplit' x) := by
  obtain ⟨μ, rfl⟩ := mk_torusCocycle_surjective hsplit' x
  simp [torusCocycle_map hsplit]

/-! ### Newton points and Galois cohomology -/

variable (H) in
/-- **The Newton point of a class in `B(ℝ, T)`** for a commutative group `T` over `ℝ`, as an element
of the group `Hom(X, ℤ)` of cocharacters, where `X` is the group of characters of `T` over `ℂ`. It
is multiplicative in the class. -/
noncomputable def torusNewtonPoint : KottwitzSet H →* Multiplicative (CocharacterGroup ℝ ℂ H) :=
  (cocharacterOfBialgHomMonoidHom ℝ ℂ ℂ H).comp (AlgebraicH1.newtonPointHom extension H)

omit [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))] in
@[simp]
theorem torusNewtonPoint_mk (b : AlgebraicCocycle extension H) :
    torusNewtonPoint H (.mk b) = .ofAdd (cocharacterOfBialgHom ℂ b.newtonPoint) := by
  simp [torusNewtonPoint]

/-- The Newton point of the class in `B(ℝ, T)` that corresponds to the class of `μ` in the
coinvariants is `μ + σ μ`, where `σ` is complex conjugation. -/
theorem torusNewtonPoint_torusKottwitzMulEquiv_symm_ofAdd_mk (μ : CocharacterGroup ℝ ℂ H) :
    torusNewtonPoint H ((torusKottwitzMulEquiv hsplit).symm
        (.ofAdd (Coinvariants.mk (cocharacterAut H conjAe).zpowersRepresentation μ))) =
      .ofAdd (μ + cocharacterAut H conjAe μ) := by
  simp

omit [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))] in
/-- **Newton points are invariant under complex conjugation.** -/
@[simp]
theorem cocharacterAut_torusNewtonPoint (x : KottwitzSet H) :
    cocharacterAut H conjAe (torusNewtonPoint H x).toAdd = (torusNewtonPoint H x).toAdd := by
  induction x using AlgebraicH1.induction_on with | h b =>
  rw [torusNewtonPoint_mk, toAdd_ofAdd, ← cocharacterOfBialgHom_scalarConjCocharacter,
    b.scalarConjCocharacter_newtonPoint]

/-- **The Galois cohomology of a real torus**: `H¹(Gal(ℂ/ℝ), T(ℂ))` is isomorphic to the torsion
subgroup of the coinvariants of complex conjugation on the cocharacters. The isomorphism is the
restriction of `torusKottwitzMulEquiv`. -/
noncomputable def torusNonabelianH1MulEquiv :
    NonabelianH1 (ℂ ≃ₐ[ℝ] ℂ) (GaloisPoints ℝ H ℂ) ≃*
      CommGroup.torsion
        (Multiplicative (cocharacterAut H conjAe).zpowersRepresentation.Coinvariants) :=
  (MonoidHom.ofInjective (f := AlgebraicH1.ofNonabelianH1Hom extension H)
    fun _ _ h ↦ AlgebraicH1.ofNonabelianH1_injective extension H (by simpa using h)).trans <|
  (MulEquiv.subgroupCongr (AlgebraicH1.range_ofNonabelianH1Hom_eq_torsion)).trans <|
  ((torusKottwitzMulEquiv hsplit).subgroupMap _).trans <|
  MulEquiv.subgroupCongr (torusKottwitzMulEquiv hsplit).map_torsion

/-- The isomorphism for `H¹(Gal(ℂ/ℝ), T(ℂ))` is the restriction of the isomorphism for `B(ℝ, T)`. -/
@[simp]
theorem coe_torusNonabelianH1MulEquiv (x : NonabelianH1 (ℂ ≃ₐ[ℝ] ℂ) (GaloisPoints ℝ H ℂ)) :
    (torusNonabelianH1MulEquiv hsplit x : Multiplicative _) =
      torusKottwitzMulEquiv hsplit (AlgebraicH1.ofNonabelianH1 x) := by
  rw [← AlgebraicH1.ofNonabelianH1Hom_apply]
  -- each factor of the composite acts on the underlying elements by definition
  rfl

/-! ### Split tori -/

section Split

variable (htriv : ∀ χ : CharacterGroup ℝ ℂ H, conjAe • χ = χ)

omit [Coalgebra.IsCocomm ℝ H] in
include htriv in
/-- **`B(ℝ, T)` for a split torus**, such as `𝔾ₘ`: if complex conjugation acts trivially on the
characters, every class is the class of the algebraic 1-cocycle of a unique cocharacter. -/
theorem mk_torusCocycle_bijective_of_smul_eq :
    Function.Bijective fun μ ↦ (AlgebraicH1.mk (torusCocycle hsplit μ) : KottwitzSet H) := by
  refine ⟨fun μ μ' h ↦ ?_, mk_torusCocycle_surjective hsplit⟩
  rw [mk_torusCocycle_eq_mk_torusCocycle_iff, AddEquiv.zpowersRepresentation_mk_eq_mk_iff,
    cocharacterAut_eq_refl_of_smul_eq htriv] at h
  simpa using h

omit [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))] in
include htriv in
/-- If complex conjugation acts trivially on the characters, the Newton point of the class of the
algebraic 1-cocycle of `μ` is `2 μ`. -/
theorem torusNewtonPoint_mk_torusCocycle_of_smul_eq (μ : CocharacterGroup ℝ ℂ H) :
    torusNewtonPoint H (.mk (torusCocycle hsplit μ)) = .ofAdd (2 • μ) := by
  rw [torusNewtonPoint_mk, newtonPoint_torusCocycle,
    cocharacterOfBialgHom_cocharacterOfBialgHomEquiv_symm, cocharacterAut_eq_refl_of_smul_eq htriv,
    AddEquiv.refl_apply, two_nsmul]

end Split

/-! ### Tori on which complex conjugation acts by inversion -/

section Inv

variable (hinv : ∀ χ : CharacterGroup ℝ ℂ H, conjAe • χ = χ⁻¹)

omit [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))] in
include hinv in
/-- If complex conjugation acts on the characters by inversion, all Newton points vanish. -/
theorem torusNewtonPoint_eq_one_of_smul_eq_inv : torusNewtonPoint H = 1 := by
  refine MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective ?_
  have h := cocharacterAut_torusNewtonPoint x
  rw [cocharacterAut_eq_neg_of_smul_eq_inv hinv, AddEquiv.neg_apply, neg_eq_iff_add_eq_zero,
    ← two_zsmul] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

omit [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))] [Coalgebra.IsCocomm ℝ H] in
include hsplit hinv in
/-- **`B(ℝ, T)` for a torus on whose characters complex conjugation acts by inversion**, such as
`U(1)`, is `H¹(Gal(ℂ/ℝ), T(ℂ))`. -/
theorem ofNonabelianH1_bijective_of_smul_eq_inv :
    Function.Bijective (AlgebraicH1.ofNonabelianH1 : _ → KottwitzSet H) := by
  have := hsplit.isCocomm
  refine ⟨AlgebraicH1.ofNonabelianH1_injective extension H, fun x ↦ ?_⟩
  have h : x ∈ (AlgebraicH1.ofNonabelianH1Hom extension H).range := by
    rw [AlgebraicH1.range_ofNonabelianH1Hom, MonoidHom.mem_ker]
    apply (cocharacterOfBialgHomMonoidHom_bijective hsplit).injective
    rw [map_one]
    exact DFunLike.congr_fun (torusNewtonPoint_eq_one_of_smul_eq_inv hinv) x
  simpa using h

/-- **`B(ℝ, T)` for a torus on whose characters complex conjugation acts by inversion**, such as
`U(1)`, is isomorphic to the group of cocharacters modulo `2`. -/
noncomputable def torusKottwitzMulEquivOfSMulEqInv :
    KottwitzSet H ≃* Multiplicative (CocharacterGroup ℝ ℂ H ⧸
      (Ideal.span {(2 : ℤ)} • ⊤ : Submodule ℤ (CocharacterGroup ℝ ℂ H))) :=
  (torusKottwitzMulEquiv hsplit).trans <| AddEquiv.toMultiplicative <|
    (Submodule.quotEquivOfEq _ _ (by
      rw [cocharacterAut_eq_neg_of_smul_eq_inv hinv])).toAddEquiv.trans
      (zpowersRepresentationNegCoinvariantsEquiv (CocharacterGroup ℝ ℂ H)).toAddEquiv

/-- The class of the algebraic 1-cocycle of `μ` goes to the class of `μ` modulo `2`. -/
@[simp]
theorem torusKottwitzMulEquivOfSMulEqInv_mk_torusCocycle (μ : CocharacterGroup ℝ ℂ H) :
    torusKottwitzMulEquivOfSMulEqInv hsplit hinv (.mk (torusCocycle hsplit μ)) =
      .ofAdd (Submodule.Quotient.mk μ) := by
  rw [torusKottwitzMulEquivOfSMulEqInv, MulEquiv.trans_apply, torusKottwitzMulEquiv_mk_torusCocycle]
  exact congrArg Multiplicative.ofAdd (zpowersRepresentationNegCoinvariantsEquiv_mk _ μ)

end Inv

end Defs

end WeilGroupReal

namespace WeilGroupComplex

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] [Coalgebra.IsCocomm ℂ H]
  (hsplit : SplitsOver ℂ ℂ H)

/-- **Kottwitz's isomorphism for a complex torus.** Let `T = Spec H` be a commutative affine group
over `ℂ` which is diagonalizable, that is, the group `X` of its characters spans `ℂ ⊗[ℂ] H`. Then
the Newton map is an isomorphism from `B(ℂ, T)` to the group `Hom(X, ℤ)` of cocharacters. -/
noncomputable def torusKottwitzMulEquiv :
    KottwitzSet H ≃* Multiplicative (CocharacterGroup ℂ ℂ H) :=
  .ofBijective
    ((cocharacterOfBialgHomMonoidHom ℂ ℂ ℂ H).comp (AlgebraicH1.newtonPointHom extension H)) <|
    (cocharacterOfBialgHomMonoidHom_bijective hsplit).comp
      (AlgebraicH1.newtonPointHom_bijective extension H)

/-- The class of an algebraic 1-cocycle goes to its Newton point. -/
@[simp]
theorem torusKottwitzMulEquiv_mk (b : AlgebraicCocycle extension H) :
    torusKottwitzMulEquiv hsplit (.mk b) = .ofAdd (cocharacterOfBialgHom ℂ b.newtonPoint) := by
  simp [torusKottwitzMulEquiv]

/-- The class in `B(ℂ, T)` that corresponds to a cocharacter is that of the algebraic 1-cocycle of
the cocharacter. -/
@[simp]
theorem torusKottwitzMulEquiv_symm_ofAdd (μ : CocharacterGroup ℂ ℂ H) :
    (torusKottwitzMulEquiv hsplit).symm (.ofAdd μ) =
      .mk (.ofCocharacter ((cocharacterOfBialgHomEquiv ℂ hsplit).symm μ)) := by
  simp [MulEquiv.symm_apply_eq]

end WeilGroupComplex

end TauCeti.ClassFieldTheory
