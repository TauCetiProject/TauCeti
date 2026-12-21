/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Cardinality
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.SubgroupCharacter
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability

/-!
# The characters of an isogeny of prime degree

Let `φ : W₁ → W₂` be an isogeny of elliptic curves over a field `K`, of prime degree `p`
invertible in `K`. Read on the points over a separable closure `Kˢ`, its kernel
`C = E₁(Kˢ)[φ]` is a `G_K`-stable subgroup of `E₁(Kˢ)[p]` of order `p`
(`TauCeti.Isogeny.natCard_kerTorsionCoeff`). So `φ` has a **kernel character** and a **quotient
character**, those of `C` (`WeierstrassCurve.kernelCharacter`,
`WeierstrassCurve.quotientCharacter`):

```text
φ.kernelCharacter hφ hp, φ.quotientCharacter hφ hp : G_K →* (ZMod p)ˣ,
σ • P = φ_C(σ) • P  (φ P = 0),        σ • φ(Q) = ψ_C(σ) • φ(Q)  (Q ∈ E₁(Kˢ)[p]).
```

The second equation says that `G_K` acts on the image `φ(E₁(Kˢ)[p])` through `ψ_C`. That image is
the kernel of the dual isogeny `φ̂ : W₂ → W₁`, and `φ̂` maps `E₂(Kˢ)[p]` onto `C`. Hence the dual
isogeny exchanges the two characters (`TauCeti.Isogeny.kernelCharacter_dual`,
`TauCeti.Isogeny.quotientCharacter_dual`):

```text
φ_(ker φ̂) = ψ_C,        ψ_(ker φ̂) = φ_C.
```

Their product is the mod-`p` cyclotomic character, `φ_C · ψ_C = ω_p`, by the Weil pairing
(`TauCeti.Isogeny.kernelCharacter_mul_quotientCharacter`). The kernel character is trivial exactly
when the kernel of `φ` contains a nonzero point of `E₁(K)`
(`TauCeti.Isogeny.kernelCharacter_eq_one_iff_exists_pointMap_eq_zero`); then the dual isogeny has
kernel character `ω_p`. These are the characters of a rational isogeny of prime degree, for
instance a rational `3`-isogeny of an elliptic curve over `ℚ`, whose restrictions to decomposition
groups govern the local behaviour of `φ`.

## Main definitions

* `TauCeti.Isogeny.Hom.kerTorsionCoeff`: the kernel `E₁(Kˢ)[n][f]` of a morphism `f` on the
  `n`-torsion over `Kˢ`, a `G_K`-stable subgroup of `E₁(Kˢ)[n]`.
* `TauCeti.Isogeny.kernelCharacter`: the character by which `G_K` acts on the kernel of `φ`.
* `TauCeti.Isogeny.quotientCharacter`: the character by which `G_K` acts on `E₁(Kˢ)[p] ⧸ ker φ`.

## Main results

* `TauCeti.Isogeny.natCard_kerTorsionCoeff`: the kernel of `φ` on `E₁(Kˢ)[deg φ]` has `deg φ`
  points when `deg φ` is invertible in `K`.
* `TauCeti.Isogeny.smul_eq_kernelCharacter_nsmul`,
  `TauCeti.Isogeny.smul_pointCoeffMap_eq_quotientCharacter_nsmul`: the defining equations.
* `TauCeti.Isogeny.kernelCharacter_eq_one_iff_exists_pointMap_eq_zero`: `φ_C = 1` exactly when
  `ker φ` has a nonzero rational point.
* `TauCeti.Isogeny.kernelCharacter_mul_quotientCharacter`: `φ_C · ψ_C = ω_p`.
* `TauCeti.Isogeny.kernelCharacter_dual`, `TauCeti.Isogeny.quotientCharacter_dual`: the dual
  isogeny exchanges the kernel and quotient characters.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.10, III.6.1 and III.8.1.
* F. Castella, G. Grossi, J. Lee and C. Skinner, *On the anticyclotomic Iwasawa theory of rational
  elliptic curves at Eisenstein primes*, Invent. Math. 227 (2022), 517–580, Introduction.
-/

public section

noncomputable section

open WeierstrassCurve

namespace TauCeti.Isogeny

open Hom

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-! ### The kernel of a morphism on the `n`-torsion -/

namespace Hom

/-- **The kernel `E₁(Kˢ)[n][f]`** of a morphism `f : W₁ → W₂` over `K` on the `n`-torsion of `W₁`
over `Kˢ`, as a subgroup of `E₁(Kˢ)[n]`. It is `G_K`-stable
(`TauCeti.Isogeny.Hom.smul_mem_kerTorsionCoeff`). -/
def kerTorsionCoeff (f : Hom W₁.toAffine W₂.toAffine) (n : ℕ) :
    AddSubgroup (W₁.TorsionCoeff n) :=
  (f.pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker.addSubgroupOf
    (AddSubgroup.torsionBy W₁.PointCoeff n)

variable {f : Hom W₁.toAffine W₂.toAffine} {n : ℕ}

/-- A point of `E₁(Kˢ)[n]` lies in `E₁(Kˢ)[n][f]` exactly when `f` sends it to `O`. -/
@[simp]
theorem mem_kerTorsionCoeff {P : W₁.TorsionCoeff n} :
    P ∈ f.kerTorsionCoeff n ↔ f.pointCoeffMap P = 0 := by
  rw [kerTorsionCoeff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker,
    AddMonoidHom.coe_ofClass]

/-- The Galois action commutes with `f`, so it preserves `E₁(Kˢ)[n][f]`. -/
theorem smul_mem_kerTorsionCoeff (σ : AbsoluteGaloisGroup K) {P : W₁.TorsionCoeff n}
    (hP : P ∈ f.kerTorsionCoeff n) : σ • P ∈ f.kerTorsionCoeff n := by
  rw [mem_kerTorsionCoeff] at hP ⊢
  rw [coe_smul_torsionCoeff, map_smul, hP, smul_zero]

end Hom

/-! ### The kernel of an isogeny of degree `n` -/

variable (φ : Isogeny W₁.toAffine W₂.toAffine) {n : ℕ}

/-- **The kernel of an isogeny of degree `n` has `n` points over `Kˢ`** when `n` is invertible in
`K`: then `φ` is separable, so its kernel on the points over `Kˢ` has `deg φ` points, all killed
by `deg φ`. -/
theorem natCard_kerTorsionCoeff (hφ : φ.degree = n) (hn : IsUnit (n : K)) :
    Nat.card ((ofIsogeny φ).kerTorsionCoeff n) = n := by
  subst hφ
  have := (φ.isSeparable_dual_and_self_iff.2 hn.ne_zero).2
  refine (Nat.card_congr ?_).trans φ.natCard_kerCoeff_eq_degree
  exact
    { toFun P := ⟨P.val.val, Hom.mem_kerTorsionCoeff.1 P.property⟩
      invFun P := ⟨φ.kerCoeffToTorsionCoeff P, Hom.mem_kerTorsionCoeff.2 <| by
        rw [coe_kerCoeffToTorsionCoeff]
        exact P.property⟩
      left_inv _ := Subtype.ext (Subtype.ext (φ.coe_kerCoeffToTorsionCoeff _))
      right_inv _ := Subtype.ext (φ.coe_kerCoeffToTorsionCoeff _) }

/-- A point of `E₁(Kˢ)` killed by an isogeny of degree `n` is killed by `n`. -/
private theorem mem_torsionBy_of_pointCoeffMap_eq_zero (hφ : φ.degree = n) {P : W₁.PointCoeff}
    (hP : (ofIsogeny φ).pointCoeffMap P = 0) : P ∈ AddSubgroup.torsionBy W₁.PointCoeff n := by
  rw [AddSubgroup.torsionBy.nsmul_iff, ← hφ, ← pointCoeffMap_dual_pointCoeffMap, hP, map_zero]

/-! ### The kernel character -/

variable {p : ℕ} [hp' : Fact p.Prime] (hφ : φ.degree = p) (hp : IsUnit (p : K))

/-- **The kernel character** `φ_C : G_K → (ℤ/p)ˣ` of an isogeny `φ` of prime degree `p` invertible
in `K`: the character by which `G_K` acts on the kernel `C` of `φ` on the points over `Kˢ`, so that
`σ • P = φ_C(σ) • P` whenever `φ P = 0` (`TauCeti.Isogeny.smul_eq_kernelCharacter_nsmul`). -/
def kernelCharacter : AbsoluteGaloisGroup K →* (ZMod p)ˣ :=
  W₁.kernelCharacter ((ofIsogeny φ).kerTorsionCoeff p) (fun σ _ ↦ Hom.smul_mem_kerTorsionCoeff σ)
    (φ.natCard_kerTorsionCoeff hφ hp)

/-- The kernel character of `φ` is the kernel character of the subgroup `ker φ` of
`E₁(Kˢ)[p]`. -/
theorem kernelCharacter_def :
    φ.kernelCharacter hφ hp = W₁.kernelCharacter ((ofIsogeny φ).kerTorsionCoeff p)
      (fun σ _ ↦ Hom.smul_mem_kerTorsionCoeff σ) (φ.natCard_kerTorsionCoeff hφ hp) :=
  (rfl)

/-- **The defining equation of the kernel character**: `σ • P = φ_C(σ) • P` for every point `P` of
`E₁(Kˢ)` killed by `φ`. -/
theorem smul_eq_kernelCharacter_nsmul (σ : AbsoluteGaloisGroup K) {P : W₁.PointCoeff}
    (hP : (ofIsogeny φ).pointCoeffMap P = 0) :
    σ • P = ((φ.kernelCharacter hφ hp σ : (ZMod p)ˣ) : ZMod p).val • P := by
  rw [kernelCharacter_def]
  simpa using congrArg Subtype.val <| W₁.smul_eq_kernelCharacter_nsmul _ _ _ σ
    (P := ⟨P, φ.mem_torsionBy_of_pointCoeffMap_eq_zero hφ hP⟩) (Hom.mem_kerTorsionCoeff.2 hP)

/-- **The kernel character is read off any nonzero point of the kernel**: if `σ • P = c • P` for
some `P ≠ O` with `φ P = 0`, then `φ_C(σ) = c`. -/
theorem kernelCharacter_eq_of_smul_eq {σ : AbsoluteGaloisGroup K} {P : W₁.PointCoeff}
    (hP : (ofIsogeny φ).pointCoeffMap P = 0) (hP0 : P ≠ 0) {c : (ZMod p)ˣ}
    (h : σ • P = (c : ZMod p).val • P) : φ.kernelCharacter hφ hp σ = c :=
  (congrArg (· σ) (φ.kernelCharacter_def hφ hp)).trans <| W₁.kernelCharacter_eq_of_smul_eq _ _ _
    (P := ⟨P, φ.mem_torsionBy_of_pointCoeffMap_eq_zero hφ hP⟩) (Hom.mem_kerTorsionCoeff.2 hP)
    (fun h0 ↦ hP0 (congrArg Subtype.val h0)) (Subtype.ext (by simpa using h))

/-- **The kernel of the kernel character**: `φ_C(σ) = 1` exactly when `σ` fixes every point of
`E₁(Kˢ)` killed by `φ`. -/
theorem kernelCharacter_eq_one_iff {σ : AbsoluteGaloisGroup K} :
    φ.kernelCharacter hφ hp σ = 1 ↔
      ∀ P : W₁.PointCoeff, (ofIsogeny φ).pointCoeffMap P = 0 → σ • P = P := by
  rw [kernelCharacter_def, WeierstrassCurve.kernelCharacter_eq_one_iff]
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ Subtype.ext ?_⟩
  · simpa using congrArg Subtype.val
      (h ⟨P, φ.mem_torsionBy_of_pointCoeffMap_eq_zero hφ hP⟩ (Hom.mem_kerTorsionCoeff.2 hP))
  · simpa using h P (Hom.mem_kerTorsionCoeff.1 hP)

/-- **The kernel character is continuous** for the Krull topology on `G_K`. -/
theorem continuous_kernelCharacter : Continuous (φ.kernelCharacter hφ hp) :=
  W₁.continuous_kernelCharacter _ _ _

/-- **The kernel character is trivial exactly when the kernel has a rational point**: `φ_C = 1`
if and only if some point `P ≠ O` of `E₁(K)` satisfies `φ P = O`. Since the kernel has prime
order, such a point generates it. -/
theorem kernelCharacter_eq_one_iff_exists_pointMap_eq_zero [DecidableEq K] :
    φ.kernelCharacter hφ hp = 1 ↔
      ∃ P : W₁.toAffine.Point, P ≠ 0 ∧ (ofIsogeny φ).pointMap P = 0 := by
  have hφ0 (P : W₁.toAffine.Point) :
      (ofIsogeny φ).pointCoeffMap (W₁.basePointCoeff P) = 0 ↔ (ofIsogeny φ).pointMap P = 0 := by
    rw [Hom.pointCoeffMap_basePointCoeff, ← map_zero W₂.basePointCoeff,
      W₂.basePointCoeff_injective.eq_iff]
  constructor
  · intro h
    -- A nonzero point of the kernel `C` of `φ` on `E₁(Kˢ)[p]`, fixed by every `σ`, is rational.
    have hC := φ.natCard_kerTorsionCoeff hφ hp
    have : Finite ((ofIsogeny φ).kerTorsionCoeff p) :=
      Nat.finite_of_card_ne_zero (by rw [hC]; exact hp'.out.ne_zero)
    have : Nontrivial ((ofIsogeny φ).kerTorsionCoeff p) :=
      Finite.one_lt_card_iff_nontrivial.1 (by rw [hC]; exact hp'.out.one_lt)
    obtain ⟨⟨Q, hQ⟩, hQ0⟩ := exists_ne (0 : (ofIsogeny φ).kerTorsionCoeff p)
    obtain ⟨T, hT⟩ := W₁.exists_baseTorsionCoeff_eq_of_forall_smul_eq (Q := Q) fun σ ↦
      Subtype.ext <| by
        rw [coe_smul_torsionCoeff]
        exact (φ.kernelCharacter_eq_one_iff hφ hp).1 (by rw [h, one_apply]) Q
          (Hom.mem_kerTorsionCoeff.1 hQ)
    have hQT : W₁.basePointCoeff T = Q := by rw [← coe_baseTorsionCoeff, hT]
    refine ⟨T, fun hT0 ↦ hQ0 (Subtype.ext (Subtype.ext ?_)), (hφ0 T).1 ?_⟩
    · rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, ← hQT, hT0, map_zero]
    · rw [hQT]
      exact Hom.mem_kerTorsionCoeff.1 hQ
  · rintro ⟨P, hP0, hP⟩
    have : Fact (1 < p) := ⟨hp'.out.one_lt⟩
    refine MonoidHom.ext fun σ ↦ φ.kernelCharacter_eq_of_smul_eq hφ hp ((hφ0 P).2 hP)
      (fun h ↦ hP0 (W₁.basePointCoeff_injective (h.trans (map_zero _).symm))) ?_
    rw [W₁.smul_basePointCoeff, one_apply, Units.val_one, ZMod.val_one, one_smul]

/-! ### The quotient character -/

/-- **The quotient character** `ψ_C : G_K → (ℤ/p)ˣ` of an isogeny `φ` of prime degree `p`
invertible in `K`: the character by which `G_K` acts on the quotient of `E₁(Kˢ)[p]` by the kernel
`C` of `φ`. Equivalently, `G_K` acts through `ψ_C` on the image `φ(E₁(Kˢ)[p])`, so that
`σ • φ(Q) = ψ_C(σ) • φ(Q)` (`TauCeti.Isogeny.smul_pointCoeffMap_eq_quotientCharacter_nsmul`). -/
def quotientCharacter : AbsoluteGaloisGroup K →* (ZMod p)ˣ :=
  W₁.quotientCharacter ((ofIsogeny φ).kerTorsionCoeff p) (fun σ _ ↦ Hom.smul_mem_kerTorsionCoeff σ)
    hp (φ.natCard_kerTorsionCoeff hφ hp)

/-- The quotient character of `φ` is the quotient character of the subgroup `ker φ` of
`E₁(Kˢ)[p]`. -/
theorem quotientCharacter_def :
    φ.quotientCharacter hφ hp = W₁.quotientCharacter ((ofIsogeny φ).kerTorsionCoeff p)
      (fun σ _ ↦ Hom.smul_mem_kerTorsionCoeff σ) hp (φ.natCard_kerTorsionCoeff hφ hp) :=
  (rfl)

omit hp' in
/-- A point of `E₁(Kˢ)[p]` is congruent to `c • Q` modulo `ker φ` exactly when `φ` sends both to
the same point. -/
private theorem sub_nsmul_mem_kerTorsionCoeff_iff {P Q : W₁.TorsionCoeff p} {c : ℕ} :
    P - c • Q ∈ (ofIsogeny φ).kerTorsionCoeff p ↔
      (ofIsogeny φ).pointCoeffMap P = c • (ofIsogeny φ).pointCoeffMap Q := by
  rw [Hom.mem_kerTorsionCoeff, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, _root_.map_sub,
    _root_.map_nsmul, sub_eq_zero]

/-- **The defining equation of the quotient character**: `σ • φ(Q) = ψ_C(σ) • φ(Q)` for every
`Q ∈ E₁(Kˢ)[p]`. -/
theorem smul_pointCoeffMap_eq_quotientCharacter_nsmul (σ : AbsoluteGaloisGroup K)
    (Q : W₁.TorsionCoeff p) :
    σ • (ofIsogeny φ).pointCoeffMap Q =
      ((φ.quotientCharacter hφ hp σ : (ZMod p)ˣ) : ZMod p).val • (ofIsogeny φ).pointCoeffMap Q := by
  rw [quotientCharacter_def]
  have h := (φ.sub_nsmul_mem_kerTorsionCoeff_iff).1
    (W₁.smul_sub_quotientCharacter_nsmul_mem _ (fun σ _ ↦ Hom.smul_mem_kerTorsionCoeff σ) hp
      (φ.natCard_kerTorsionCoeff hφ hp) σ Q)
  rwa [coe_smul_torsionCoeff, map_smul] at h

/-- **The quotient character is read off any point not killed by `φ`**: if
`σ • φ(Q) = c • φ(Q) ≠ O` for some `Q ∈ E₁(Kˢ)[p]`, then `ψ_C(σ) = c`. -/
theorem quotientCharacter_eq_of_smul_pointCoeffMap_eq {σ : AbsoluteGaloisGroup K}
    {Q : W₁.TorsionCoeff p} (hQ : (ofIsogeny φ).pointCoeffMap Q ≠ 0) {c : (ZMod p)ˣ}
    (h : σ • (ofIsogeny φ).pointCoeffMap Q = (c : ZMod p).val • (ofIsogeny φ).pointCoeffMap Q) :
    φ.quotientCharacter hφ hp σ = c :=
  (congrArg (· σ) (φ.quotientCharacter_def hφ hp)).trans <|
    W₁.quotientCharacter_eq_of_smul_sub_mem _ _ hp _ (fun h' ↦ hQ (Hom.mem_kerTorsionCoeff.1 h'))
    ((φ.sub_nsmul_mem_kerTorsionCoeff_iff).2 (by rwa [coe_smul_torsionCoeff, map_smul]))

/-- **The kernel of the quotient character**: `ψ_C(σ) = 1` exactly when `σ` fixes every point of
the image `φ(E₁(Kˢ)[p])`. -/
theorem quotientCharacter_eq_one_iff {σ : AbsoluteGaloisGroup K} :
    φ.quotientCharacter hφ hp σ = 1 ↔
      ∀ Q : W₁.TorsionCoeff p,
        σ • (ofIsogeny φ).pointCoeffMap Q = (ofIsogeny φ).pointCoeffMap Q := by
  rw [quotientCharacter_def, WeierstrassCurve.quotientCharacter_eq_one_iff]
  refine forall_congr' fun Q ↦ ?_
  rw [← one_nsmul Q, φ.sub_nsmul_mem_kerTorsionCoeff_iff, one_nsmul, coe_smul_torsionCoeff,
    map_smul, one_nsmul]

/-- **The quotient character is continuous** for the Krull topology on `G_K`. -/
theorem continuous_quotientCharacter : Continuous (φ.quotientCharacter hφ hp) :=
  W₁.continuous_quotientCharacter _ _ _ _

/-! ### The product of the characters and the dual isogeny -/

/-- **The product of the kernel and quotient characters of `φ` is the cyclotomic character**,
`φ_C · ψ_C = ω_p`, where `ω_p` is Mathlib's mod-`p` cyclotomic character of `Kˢ`. The hypothesis
`hμ` is the one Mathlib's `modularCyclotomicCharacter` is built from. -/
theorem kernelCharacter_mul_quotientCharacter
    (hμ : Nat.card (rootsOfUnity p (SeparableClosure K)) = p) (σ : AbsoluteGaloisGroup K) :
    φ.kernelCharacter hφ hp σ * φ.quotientCharacter hφ hp σ =
      modularCyclotomicCharacter (SeparableClosure K) hμ σ.toRingEquiv :=
  W₁.kernelCharacter_mul_quotientCharacter _ _ hp _ hμ σ

include hφ hp in
/-- Some point of `E₁(Kˢ)[p]` is not killed by `φ`, since `E₁(Kˢ)[p]` has `p²` points and the
kernel only `p`. -/
private theorem exists_pointCoeffMap_ne_zero :
    ∃ Q : W₁.TorsionCoeff p, (ofIsogeny φ).pointCoeffMap Q ≠ 0 := by
  by_contra! h
  have hC := φ.natCard_kerTorsionCoeff hφ hp
  have htop : (ofIsogeny φ).kerTorsionCoeff p = ⊤ :=
    eq_top_iff.2 fun Q _ ↦ Hom.mem_kerTorsionCoeff.2 (h Q)
  rw [htop, AddSubgroup.card_top,
    W₁.natCard_torsionCoeff hp] at hC
  nlinarith [hp'.out.two_le]

/-- **The kernel character of the dual isogeny is the quotient character**: `G_K` acts on the
kernel `φ(E₁(Kˢ)[p])` of `φ̂` through `ψ_C`. -/
theorem kernelCharacter_dual :
    φ.dual.kernelCharacter (φ.degree_dual.trans hφ) hp = φ.quotientCharacter hφ hp := by
  refine MonoidHom.ext fun σ ↦ ?_
  obtain ⟨Q, hQ⟩ := φ.exists_pointCoeffMap_ne_zero hφ hp
  refine φ.dual.kernelCharacter_eq_of_smul_eq _ hp ?_ hQ
    (φ.smul_pointCoeffMap_eq_quotientCharacter_nsmul hφ hp σ Q)
  rw [pointCoeffMap_dual_pointCoeffMap, hφ]
  exact AddSubgroup.torsionBy.nsmul_iff.1 Q.property

/-- **The quotient character of the dual isogeny is the kernel character**: `φ̂` maps
`E₂(Kˢ)[p]` into the kernel of `φ`, on which `G_K` acts through `φ_C`. -/
theorem quotientCharacter_dual :
    φ.dual.quotientCharacter (φ.degree_dual.trans hφ) hp = φ.kernelCharacter hφ hp := by
  refine MonoidHom.ext fun σ ↦ ?_
  obtain ⟨R, hR⟩ := φ.dual.exists_pointCoeffMap_ne_zero (φ.degree_dual.trans hφ) hp
  refine φ.dual.quotientCharacter_eq_of_smul_pointCoeffMap_eq _ hp hR ?_
  refine φ.smul_eq_kernelCharacter_nsmul hφ hp σ ?_
  rw [pointCoeffMap_pointCoeffMap_dual, hφ]
  exact AddSubgroup.torsionBy.nsmul_iff.1 R.property

end TauCeti.Isogeny
