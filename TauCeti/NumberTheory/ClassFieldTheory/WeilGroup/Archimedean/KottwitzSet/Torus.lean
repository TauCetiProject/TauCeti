/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicCocycle.NewtonCocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Pairing
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.KottwitzSet.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.GaloisPoints
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.RealTorus
import TauCeti.Algebra.Group.Subgroup.Map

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
* `TauCeti.ClassFieldTheory.WeilGroupReal.torusNonabelianH1MulEquiv`: the isomorphism of
  `H¹(Gal(ℂ/ℝ), T(ℂ))` with the torsion of the coinvariants.
* `TauCeti.ClassFieldTheory.WeilGroupReal.torusKottwitzMulEquivOfCocharacterAutEqNeg`: the
  isomorphism of `B(ℝ, T)` with `X_* / 2 X_*` if `σ` acts on `X_*` by `-1`.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.torusKottwitzMulEquiv`: the isomorphism of `B(ℂ, T)`
  with `X_*`.

## Main results

* `TauCeti.ClassFieldTheory.WeilGroupReal.torusKottwitzMulEquiv_map`: naturality in `T` for real
  tori. For complex tori this is naturality of the Newton point,
  `TauCeti.AlgebraicH1.newtonCocharacter_map`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.torusKottwitzMulEquiv_symm_ofAdd_mk`,
  `TauCeti.ClassFieldTheory.WeilGroupReal.newtonPoint_torusCocycle`: the class that corresponds to
  the class of `μ` is that of `torusCocycle hsplit μ`, whose Newton point is `μ + σ μ`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.mk_torusCocycle_bijective_of_cocharacterAut_eq_refl`: if
  `σ` acts trivially on `X_*`, then `B(ℝ, T)` is in bijection with `X_*`.

The Newton point of a class, as an element of `X_*`, is `TauCeti.AlgebraicH1.newtonCocharacter`. If
`σ` acts on `X_*` by `-1`, then `B(ℝ, T)` is `H¹(Gal(ℂ/ℝ), T(ℂ))` by
`TauCeti.AlgebraicH1.ofNonabelianH1_bijective_of_cocharacterAut_eq_neg`.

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
theorem map_torusCocycle {H' : Type*} [CommRing H'] [HopfAlgebra ℝ H']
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

/-- The algebraic 1-cocycle of a sum of cocharacters is the product of their algebraic
1-cocycles. -/
@[simp]
theorem torusCocycle_add (μ μ' : CocharacterGroup ℝ ℂ H) :
    torusCocycle hsplit (μ + μ') = torusCocycle hsplit μ * torusCocycle hsplit μ' :=
  algebraicCocycle_ext_j (cocharacterOfBialgHom_injective hsplit (by simp; abel))
    (by simp [ofAdd_add])

/-- The algebraic 1-cocycle of a cocharacter, as a homomorphism from the cocharacters to the group
of algebraic 1-cocycles. -/
noncomputable def torusCocycleHom :
    Multiplicative (CocharacterGroup ℝ ℂ H) →* AlgebraicCocycle extension H :=
  .mk' (fun μ ↦ torusCocycle hsplit μ.toAdd) fun μ μ' ↦ torusCocycle_add hsplit μ.toAdd μ'.toAdd

@[simp]
theorem torusCocycleHom_apply (μ : Multiplicative (CocharacterGroup ℝ ℂ H)) :
    torusCocycleHom hsplit μ = torusCocycle hsplit μ.toAdd :=
  (rfl)

@[simp]
theorem torusCocycle_zero : torusCocycle hsplit 0 = 1 :=
  map_one (torusCocycleHom hsplit)

@[simp]
theorem torusCocycle_neg (μ : CocharacterGroup ℝ ℂ H) :
    torusCocycle hsplit (-μ) = (torusCocycle hsplit μ)⁻¹ :=
  map_inv (torusCocycleHom hsplit) (.ofAdd μ)

@[simp]
theorem torusCocycle_sub (μ μ' : CocharacterGroup ℝ ℂ H) :
    torusCocycle hsplit (μ - μ') = torusCocycle hsplit μ / torusCocycle hsplit μ' :=
  map_div (torusCocycleHom hsplit) (.ofAdd μ) (.ofAdd μ')

@[simp]
theorem torusCocycle_nsmul (n : ℕ) (μ : CocharacterGroup ℝ ℂ H) :
    torusCocycle hsplit (n • μ) = torusCocycle hsplit μ ^ n :=
  map_pow (torusCocycleHom hsplit) (.ofAdd μ) n

@[simp]
theorem torusCocycle_zsmul (n : ℤ) (μ : CocharacterGroup ℝ ℂ H) :
    torusCocycle hsplit (n • μ) = torusCocycle hsplit μ ^ n :=
  map_zpow (torusCocycleHom hsplit) (.ofAdd μ) n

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
    ((MonoidHom.id _).toCoinvariants (cocharacterAut H conjAe).zpowersRepresentation).ker := by
  ext μ
  simp only [MonoidHom.mem_ker]
  rw [← toAdd_eq_zero]
  simpa [torusClassHom_apply] using
    mk_torusCocycle_eq_mk_torusCocycle_iff hsplit (μ := μ.toAdd) (μ' := 0)

/-! ### The isomorphism -/

/-- **Kottwitz's isomorphism for a real torus.** Let `T = Spec H` be a commutative affine group over
`ℝ` whose characters over `ℂ` span `ℂ ⊗[ℝ] H` and form a free abelian group `X`. Then `B(ℝ, T)` is
isomorphic to the coinvariants of complex conjugation on the group `Hom(X, ℤ)` of cocharacters. The
class of the algebraic 1-cocycle `torusCocycle hsplit μ` goes to the class of `μ`. -/
noncomputable def torusKottwitzMulEquiv : KottwitzSet H ≃*
    Multiplicative (cocharacterAut H conjAe).zpowersRepresentation.Coinvariants :=
  (QuotientGroup.liftEquiv _ (torusClassHom_surjective hsplit) rfl).symm.trans <|
    QuotientGroup.liftEquiv _ (MonoidHom.toCoinvariants_surjective Function.surjective_id)
      (ker_torusClassHom hsplit)

private theorem torusKottwitzMulEquiv_torusClassHom (μ : Multiplicative (CocharacterGroup ℝ ℂ H)) :
    torusKottwitzMulEquiv hsplit (torusClassHom hsplit μ) =
      (MonoidHom.id _).toCoinvariants (cocharacterAut H conjAe).zpowersRepresentation μ := by
  rw [torusKottwitzMulEquiv, MulEquiv.trans_apply,
    ← QuotientGroup.liftEquiv_mk _ (torusClassHom_surjective hsplit) rfl,
    MulEquiv.symm_apply_apply, QuotientGroup.liftEquiv_mk]

/-- The class of the algebraic 1-cocycle of `μ` goes to the class of `μ` in the coinvariants. -/
@[simp]
theorem torusKottwitzMulEquiv_mk_torusCocycle (μ : CocharacterGroup ℝ ℂ H) :
    torusKottwitzMulEquiv hsplit (.mk (torusCocycle hsplit μ)) =
      .ofAdd (Coinvariants.mk (cocharacterAut H conjAe).zpowersRepresentation μ) := by
  have h := torusKottwitzMulEquiv_torusClassHom hsplit (.ofAdd μ)
  rw [torusClassHom_apply, toAdd_ofAdd] at h
  exact h.trans (Multiplicative.toAdd.injective (by simp))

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
  simp [map_torusCocycle hsplit]

/-! ### Galois cohomology -/

/-- **The Galois cohomology of a real torus**: `H¹(Gal(ℂ/ℝ), T(ℂ))` is isomorphic to the torsion
subgroup of the coinvariants of complex conjugation on the cocharacters. The isomorphism is the
restriction of `torusKottwitzMulEquiv`. -/
noncomputable def torusNonabelianH1MulEquiv :
    NonabelianH1 (ℂ ≃ₐ[ℝ] ℂ) (GaloisPoints ℝ H ℂ) ≃*
      CommGroup.torsion
        (Multiplicative (cocharacterAut H conjAe).zpowersRepresentation.Coinvariants) :=
  (MonoidHom.ofInjective (show Function.Injective (AlgebraicH1.ofNonabelianH1Hom extension H) from
    fun _ _ h ↦ AlgebraicH1.ofNonabelianH1_injective extension H (by simpa using h))).trans <|
  Subgroup.congrOfMapEq (torusKottwitzMulEquiv hsplit) <| by
    rw [AlgebraicH1.range_ofNonabelianH1Hom_eq_torsion, MulEquiv.map_torsion]

/-- The isomorphism for `H¹(Gal(ℂ/ℝ), T(ℂ))` is the restriction of the isomorphism for `B(ℝ, T)`. -/
@[simp]
theorem coe_torusNonabelianH1MulEquiv (x : NonabelianH1 (ℂ ≃ₐ[ℝ] ℂ) (GaloisPoints ℝ H ℂ)) :
    (torusNonabelianH1MulEquiv hsplit x : Multiplicative _) =
      torusKottwitzMulEquiv hsplit (AlgebraicH1.ofNonabelianH1 x) := by
  simp [torusNonabelianH1MulEquiv, MonoidHom.ofInjective_apply]

/-- The inverse of the isomorphism for `H¹(Gal(ℂ/ℝ), T(ℂ))` is the restriction of the inverse of the
isomorphism for `B(ℝ, T)`. -/
@[simp]
theorem ofNonabelianH1_torusNonabelianH1MulEquiv_symm (y : CommGroup.torsion
    (Multiplicative (cocharacterAut H conjAe).zpowersRepresentation.Coinvariants)) :
    (AlgebraicH1.ofNonabelianH1 ((torusNonabelianH1MulEquiv hsplit).symm y) : KottwitzSet H) =
      (torusKottwitzMulEquiv hsplit).symm y := by
  rw [MulEquiv.eq_symm_apply, ← coe_torusNonabelianH1MulEquiv, MulEquiv.apply_symm_apply]

/-! ### Split tori -/

section Split

omit [Coalgebra.IsCocomm ℝ H] in
/-- **`B(ℝ, T)` for a split torus**, such as `𝔾ₘ`: if complex conjugation acts trivially on the
cocharacters, every class is the class of the algebraic 1-cocycle of a unique cocharacter. If
complex conjugation acts trivially on the characters, the hypothesis holds by
`TauCeti.MultiplicativeType.cocharacterAut_eq_refl_of_smul_eq`. -/
theorem mk_torusCocycle_bijective_of_cocharacterAut_eq_refl
    (htriv : cocharacterAut H conjAe = .refl _) :
    Function.Bijective fun μ ↦ (AlgebraicH1.mk (torusCocycle hsplit μ) : KottwitzSet H) := by
  refine ⟨fun μ μ' h ↦ ?_, mk_torusCocycle_surjective hsplit⟩
  rw [mk_torusCocycle_eq_mk_torusCocycle_iff, AddEquiv.zpowersRepresentation_mk_eq_mk_iff,
    htriv] at h
  simpa using h

omit [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))] in
/-- If complex conjugation fixes the cocharacter `μ`, the Newton point of the class of the algebraic
1-cocycle of `μ` is `2 μ`. -/
theorem newtonCocharacter_mk_torusCocycle_of_cocharacterAut_eq {μ : CocharacterGroup ℝ ℂ H}
    (hμ : cocharacterAut H conjAe μ = μ) :
    AlgebraicH1.newtonCocharacter extension H (.mk (torusCocycle hsplit μ)) = .ofAdd (2 • μ) := by
  rw [AlgebraicH1.newtonCocharacter_mk, newtonPoint_torusCocycle,
    cocharacterOfBialgHom_cocharacterOfBialgHomEquiv_symm, hμ, two_nsmul]

end Split

/-! ### Tori on whose cocharacters complex conjugation acts by `-1` -/

section Inv

/-! The hypothesis is that complex conjugation acts on the cocharacters by `-1`. If it acts on the
characters by inversion, this holds by
`TauCeti.MultiplicativeType.cocharacterAut_eq_neg_of_smul_eq_inv`. -/

variable (hneg : cocharacterAut H conjAe = AddEquiv.neg _)

/-- **`B(ℝ, T)` for a torus on whose cocharacters complex conjugation acts by `-1`**, such as
`U(1)`, is isomorphic to the group of cocharacters modulo `2`. -/
noncomputable def torusKottwitzMulEquivOfCocharacterAutEqNeg :
    KottwitzSet H ≃* Multiplicative (CocharacterGroup ℝ ℂ H ⧸
      (Ideal.span {(2 : ℤ)} • ⊤ : Submodule ℤ (CocharacterGroup ℝ ℂ H))) :=
  (torusKottwitzMulEquiv hsplit).trans <| AddEquiv.toMultiplicative <|
    (Submodule.quotEquivOfEq _ _ (by rw [hneg])).toAddEquiv.trans
      (zpowersRepresentationNegCoinvariantsEquiv (CocharacterGroup ℝ ℂ H)).toAddEquiv

/-- The class of the algebraic 1-cocycle of `μ` goes to the class of `μ` modulo `2`. -/
@[simp]
theorem torusKottwitzMulEquivOfCocharacterAutEqNeg_mk_torusCocycle (μ : CocharacterGroup ℝ ℂ H) :
    torusKottwitzMulEquivOfCocharacterAutEqNeg hsplit hneg (.mk (torusCocycle hsplit μ)) =
      .ofAdd (Submodule.Quotient.mk μ) := by
  -- `Coinvariants.mk` is by definition the projection to the quotient by `Coinvariants.ker`
  have h : Submodule.quotEquivOfEq _ _ (by rw [hneg])
      (Coinvariants.mk (cocharacterAut H conjAe).zpowersRepresentation μ) =
        Coinvariants.mk (AddEquiv.neg _).zpowersRepresentation μ :=
    Submodule.quotEquivOfEq_mk _ _ _ μ
  rw [torusKottwitzMulEquivOfCocharacterAutEqNeg, MulEquiv.trans_apply,
    torusKottwitzMulEquiv_mk_torusCocycle]
  -- The factors of the composite meet in the coinvariants, written in the first factor as the
  -- quotient by `Coinvariants.ker`. So `rw` cannot evaluate the composite, and the steps are terms;
  -- the additive equivalences act as the linear equivalences from which they come.
  exact (AddEquiv.toMultiplicative_apply_apply ..).trans <| congrArg Multiplicative.ofAdd <|
    (AddEquiv.trans_apply ..).trans <| (congrArg _ h).trans <|
      zpowersRepresentationNegCoinvariantsEquiv_mk _ μ

/-- The class in `B(ℝ, T)` that corresponds to the class of `μ` modulo `2` is that of the algebraic
1-cocycle of `μ`. -/
@[simp]
theorem torusKottwitzMulEquivOfCocharacterAutEqNeg_symm_ofAdd_mk (μ : CocharacterGroup ℝ ℂ H) :
    (torusKottwitzMulEquivOfCocharacterAutEqNeg hsplit hneg).symm
        (.ofAdd (Submodule.Quotient.mk μ)) = .mk (torusCocycle hsplit μ) := by
  rw [MulEquiv.symm_apply_eq, torusKottwitzMulEquivOfCocharacterAutEqNeg_mk_torusCocycle]

end Inv

end Defs

end WeilGroupReal

namespace WeilGroupComplex

variable {H : Type*} [CommSemiring H] [HopfAlgebra ℂ H] [Coalgebra.IsCocomm ℂ H]
  (hsplit : SplitsOver ℂ ℂ H)

/-- **Kottwitz's isomorphism for a complex torus.** Let `T = Spec H` be a commutative affine group
over `ℂ` which is diagonalizable, that is, the group `X` of its characters spans `ℂ ⊗[ℂ] H`. Then
the Newton map is an isomorphism from `B(ℂ, T)` to the group `Hom(X, ℤ)` of cocharacters. -/
noncomputable def torusKottwitzMulEquiv :
    KottwitzSet H ≃* Multiplicative (CocharacterGroup ℂ ℂ H) :=
  .ofBijective (AlgebraicH1.newtonCocharacter extension H)
    (AlgebraicH1.newtonCocharacter_bijective hsplit)

/-- The isomorphism sends a class to its Newton point. -/
@[simp]
theorem torusKottwitzMulEquiv_apply (x : KottwitzSet H) :
    torusKottwitzMulEquiv hsplit x = AlgebraicH1.newtonCocharacter extension H x := by
  simp [torusKottwitzMulEquiv]

/-- The class that corresponds to the Newton point of `x` is `x`. -/
@[simp]
theorem torusKottwitzMulEquiv_symm_newtonCocharacter (x : KottwitzSet H) :
    (torusKottwitzMulEquiv hsplit).symm (AlgebraicH1.newtonCocharacter extension H x) = x := by
  rw [← torusKottwitzMulEquiv_apply hsplit, MulEquiv.symm_apply_apply]

/-- The class in `B(ℂ, T)` that corresponds to a cocharacter is that of the algebraic 1-cocycle of
the cocharacter. -/
@[simp]
theorem torusKottwitzMulEquiv_symm_ofAdd (μ : CocharacterGroup ℂ ℂ H) :
    (torusKottwitzMulEquiv hsplit).symm (.ofAdd μ) =
      .mk (.ofCocharacter ((cocharacterOfBialgHomEquiv ℂ hsplit).symm μ)) := by
  simp [MulEquiv.symm_apply_eq]

end WeilGroupComplex

end TauCeti.ClassFieldTheory
