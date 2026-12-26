/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Cardinality
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.SubgroupCharacter
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.DiagramIso
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Torsion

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

Both characters are compatible with base change: for a field extension `L/K` and a `K`-embedding
`τ : Kˢ → Lˢ`, the characters of the base change `φ_L` are those of `φ` composed with the induced
map `G_L → G_K` (`TauCeti.Isogeny.kernelCharacter_baseChange`,
`TauCeti.Isogeny.quotientCharacter_baseChange`). For the completion of a global field at a place,
this identifies the characters of the local isogeny with the restrictions of the global characters
to a decomposition group.

The characters of any `G_K`-stable subgroup `C` of order `p` of `E₁(Kˢ)[p]` are invariant under
isogenies of degree prime to `p`: such an isogeny `ι : W₁ → W₂` is injective on `E₁(Kˢ)[p]`
(`TauCeti.Isogeny.torsionCoeffMap_injective`), so it carries `C` onto a `G_K`-stable subgroup of
order `p` of `E₂(Kˢ)[p]` with the same characters
(`TauCeti.Isogeny.weierstrassCurveKernelCharacter_eq_of_coprime`,
`TauCeti.Isogeny.weierstrassCurveQuotientCharacter_eq_of_coprime`). A change of variables is an
isogeny of degree one, so the characters of `C` depend only on the `K`-isomorphism class of the
pair `(W₁, C)`.

## Main definitions

* `TauCeti.Isogeny.Hom.kerTorsionCoeff`: the kernel `E₁(Kˢ)[n][f]` of a morphism `f` on the
  `n`-torsion over `Kˢ`, a `G_K`-stable subgroup of `E₁(Kˢ)[n]`.
* `TauCeti.Isogeny.kernelCharacter`: the character by which `G_K` acts on the kernel of `φ`.
* `TauCeti.Isogeny.quotientCharacter`: the character by which `G_K` acts on `E₁(Kˢ)[p] ⧸ ker φ`.

## Main results

* `TauCeti.Isogeny.natCard_kerTorsionCoeff`: the kernel of `φ` on `E₁(Kˢ)[deg φ]` has `deg φ`
  points when `deg φ` is invertible in `K`.
* `TauCeti.Isogeny.Hom.ker_torsionCoeffMap`: the kernel of the map `E₁(Kˢ)[n] → E₂(Kˢ)[n]`
  induced by `f` is `E₁(Kˢ)[n][f]`.
* `TauCeti.Isogeny.smul_eq_kernelCharacter_nsmul`,
  `TauCeti.Isogeny.smul_pointCoeffMap_eq_quotientCharacter_nsmul`: the defining equations.
* `TauCeti.Isogeny.kernelCharacter_eq_one_iff_exists_pointMap_eq_zero`: `φ_C = 1` exactly when
  `ker φ` has a nonzero rational point.
* `TauCeti.Isogeny.kernelCharacter_mul_quotientCharacter`: `φ_C · ψ_C = ω_p`.
* `TauCeti.Isogeny.kernelCharacter_dual`, `TauCeti.Isogeny.quotientCharacter_dual`: the dual
  isogeny exchanges the kernel and quotient characters.
* `TauCeti.Isogeny.quotientCharacter_eq_one_iff_kernelCharacter_eq_modularCyclotomicCharacter`:
  `ψ_C(σ) = 1` exactly when `φ_C(σ) = ω_p(σ)`.
* `TauCeti.Isogeny.weierstrassCurveKernelCharacter_eq_of_coprime`,
  `TauCeti.Isogeny.weierstrassCurveQuotientCharacter_eq_of_coprime`: the characters of a
  `G_K`-stable subgroup of order `p` are invariant under isogenies of degree prime to `p`, in
  particular under `K`-isomorphisms.
* `TauCeti.Isogeny.kernelCharacter_baseChange`, `TauCeti.Isogeny.quotientCharacter_baseChange`:
  the characters of a base change are the restrictions of the characters along `G_L → G_K`.
* `TauCeti.Isogeny.kernelCharacter_baseChange_dual`,
  `TauCeti.Isogeny.quotientCharacter_baseChange_dual`: so the characters of the base changes of
  `φ` and of `φ̂` are exchanged.
* `TauCeti.Isogeny.DiagramIso.kerTorsionCoeffEquiv`: an isomorphism of isogeny diagrams identifies
  their `n`-torsion kernels over `Kˢ`, `G_K`-equivariantly
  (`TauCeti.Isogeny.DiagramIso.kerTorsionCoeffEquiv_smul`) and functorially in the diagram
  isomorphism.
* `TauCeti.Isogeny.DiagramIso.kernelCharacter_eq`,
  `TauCeti.Isogeny.DiagramIso.quotientCharacter_eq`: isomorphic prime-degree isogenies have equal
  kernel and quotient characters.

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

variable {f : Hom W₁.toAffine W₂.toAffine} {n : ℕ}

/-- **The kernel `E₁(Kˢ)[n][f]`** of a morphism `f : W₁ → W₂` over `K` on the `n`-torsion of `W₁`
over `Kˢ`, as a subgroup of `E₁(Kˢ)[n]`. It is `G_K`-stable
(`TauCeti.Isogeny.Hom.smul_mem_kerTorsionCoeff`). -/
def kerTorsionCoeff (f : Hom W₁.toAffine W₂.toAffine) (n : ℕ) :
    AddSubgroup (W₁.TorsionCoeff n) :=
  (f.pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker.addSubgroupOf
    (AddSubgroup.torsionBy W₁.PointCoeff n)

/-- A point of `E₁(Kˢ)[n]` lies in `E₁(Kˢ)[n][f]` exactly when `f` sends it to `O`. -/
@[simp]
theorem mem_kerTorsionCoeff {P : W₁.TorsionCoeff n} :
    P ∈ f.kerTorsionCoeff n ↔ f.pointCoeffMap P = 0 := by
  rw [kerTorsionCoeff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker,
    AddMonoidHom.coe_ofClass]

/-- The kernel of the map `E₁(Kˢ)[n] → E₂(Kˢ)[n]` induced by `f` is `E₁(Kˢ)[n][f]`. -/
theorem ker_torsionCoeffMap : (f.torsionCoeffMap n).ker = f.kerTorsionCoeff n :=
  AddSubgroup.ext fun _ ↦ mem_ker_torsionCoeffMap.trans mem_kerTorsionCoeff.symm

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
  exact (Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe fun _ hP ↦
    φ.mem_torsionBy_of_pointCoeffMap_eq_zero hP).toEquiv).trans φ.natCard_kerCoeff_eq_degree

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
    (P := ⟨P, hφ ▸ φ.mem_torsionBy_of_pointCoeffMap_eq_zero hP⟩) (Hom.mem_kerTorsionCoeff.2 hP)

/-- **The kernel character is read off any nonzero point of the kernel**: if `σ • P = c • P` for
some `P ≠ O` with `φ P = 0`, then `φ_C(σ) = c`. -/
theorem kernelCharacter_eq_of_smul_eq {σ : AbsoluteGaloisGroup K} {P : W₁.PointCoeff}
    (hP : (ofIsogeny φ).pointCoeffMap P = 0) (hP0 : P ≠ 0) {c : (ZMod p)ˣ}
    (h : σ • P = (c : ZMod p).val • P) : φ.kernelCharacter hφ hp σ = c :=
  (congrArg (· σ) (φ.kernelCharacter_def hφ hp)).trans <| W₁.kernelCharacter_eq_of_smul_eq _ _ _
    (P := ⟨P, hφ ▸ φ.mem_torsionBy_of_pointCoeffMap_eq_zero hP⟩) (Hom.mem_kerTorsionCoeff.2 hP)
    (fun h0 ↦ hP0 (congrArg Subtype.val h0)) (Subtype.ext (by simpa using h))

/-- **The kernel of the kernel character**: `φ_C(σ) = 1` exactly when `σ` fixes every point of
`E₁(Kˢ)` killed by `φ`. -/
theorem kernelCharacter_eq_one_iff {σ : AbsoluteGaloisGroup K} :
    φ.kernelCharacter hφ hp σ = 1 ↔
      ∀ P : W₁.PointCoeff, (ofIsogeny φ).pointCoeffMap P = 0 → σ • P = P := by
  rw [kernelCharacter_def, WeierstrassCurve.kernelCharacter_eq_one_iff]
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ Subtype.ext ?_⟩
  · simpa using congrArg Subtype.val
      (h ⟨P, hφ ▸ φ.mem_torsionBy_of_pointCoeffMap_eq_zero hP⟩ (Hom.mem_kerTorsionCoeff.2 hP))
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
  rw [kernelCharacter_def, WeierstrassCurve.kernelCharacter_eq_one_iff_exists_baseTorsionCoeff_mem]
  constructor
  · rintro ⟨T, hT0, hT⟩
    refine ⟨T, fun h ↦ hT0 (Subtype.ext h), (hφ0 T).1 ?_⟩
    rw [← coe_baseTorsionCoeff]
    exact Hom.mem_kerTorsionCoeff.1 hT
  · rintro ⟨P, hP0, hP⟩
    have hPp : P ∈ AddSubgroup.torsionBy W₁.toAffine.Point p := by
      rw [AddSubgroup.torsionBy.nsmul_iff, ← hφ]
      exact φ.nsmul_eq_zero_of_mem_ker_pointMapHom ((Hom.mem_ker_pointMapHom_iff _ _).2 hP)
    refine ⟨⟨P, hPp⟩, fun h ↦ hP0 (congrArg Subtype.val h), Hom.mem_kerTorsionCoeff.2 ?_⟩
    rw [coe_baseTorsionCoeff]
    exact (hφ0 P).2 hP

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

/-- **The kernel character of the dual isogeny is the quotient character**: `G_K` acts on the
kernel `φ(E₁(Kˢ)[p])` of `φ̂` through `ψ_C`. -/
theorem kernelCharacter_dual :
    φ.dual.kernelCharacter (φ.degree_dual.trans hφ) hp = φ.quotientCharacter hφ hp := by
  refine MonoidHom.ext fun σ ↦ ?_
  obtain ⟨Q, hQ⟩ := W₁.exists_notMem_of_natCard_eq _ hp (φ.natCard_kerTorsionCoeff hφ hp)
  refine φ.dual.kernelCharacter_eq_of_smul_eq _ hp ?_ (Hom.mem_kerTorsionCoeff.not.1 hQ)
    (φ.smul_pointCoeffMap_eq_quotientCharacter_nsmul hφ hp σ Q)
  rw [pointCoeffMap_dual_pointCoeffMap, hφ]
  exact AddSubgroup.torsionBy.nsmul_iff.1 Q.property

/-- **The quotient character of the dual isogeny is the kernel character**: `φ̂` maps
`E₂(Kˢ)[p]` into the kernel of `φ`, on which `G_K` acts through `φ_C`. -/
theorem quotientCharacter_dual :
    φ.dual.quotientCharacter (φ.degree_dual.trans hφ) hp = φ.kernelCharacter hφ hp := by
  refine MonoidHom.ext fun σ ↦ ?_
  obtain ⟨R, hR⟩ := W₂.exists_notMem_of_natCard_eq _ hp
    (φ.dual.natCard_kerTorsionCoeff (φ.degree_dual.trans hφ) hp)
  refine φ.dual.quotientCharacter_eq_of_smul_pointCoeffMap_eq _ hp
    (Hom.mem_kerTorsionCoeff.not.1 hR) ?_
  refine φ.smul_eq_kernelCharacter_nsmul hφ hp σ ?_
  rw [pointCoeffMap_pointCoeffMap_dual, hφ]
  exact AddSubgroup.torsionBy.nsmul_iff.1 R.property

/-- **The quotient character is trivial at `σ` exactly when the kernel character is cyclotomic
there**: `ψ_C(σ) = 1` if and only if `φ_C(σ) = ω_p(σ)`, since `φ_C · ψ_C = ω_p`. So `ψ_C = 1`
exactly when `φ_C = ω_p`, and the exclusion `φ_C ∉ {1, ω_p}` is the pair of conditions
`φ_C ≠ 1`, `ψ_C ≠ 1`, which the dual isogeny exchanges. -/
theorem quotientCharacter_eq_one_iff_kernelCharacter_eq_modularCyclotomicCharacter
    (hμ : Nat.card (rootsOfUnity p (SeparableClosure K)) = p) {σ : AbsoluteGaloisGroup K} :
    φ.quotientCharacter hφ hp σ = 1 ↔
      φ.kernelCharacter hφ hp σ =
        modularCyclotomicCharacter (SeparableClosure K) hμ σ.toRingEquiv := by
  rw [← φ.kernelCharacter_mul_quotientCharacter hφ hp hμ σ, left_eq_mul]

/-! ### Invariance under isogenies of degree prime to `p` -/

section Invariance

variable (C : AddSubgroup (W₁.TorsionCoeff p))
  (hC : ∀ σ : AbsoluteGaloisGroup K, ∀ P ∈ C, σ • P ∈ C) (hCp : Nat.card C = p)
  (C' : AddSubgroup (W₂.TorsionCoeff p))
  (hC' : ∀ σ : AbsoluteGaloisGroup K, ∀ P ∈ C', σ • P ∈ C') (hC'p : Nat.card C' = p)

/-- **The kernel character is invariant under isogenies of degree prime to `p`**: if an isogeny
`φ : W₁ → W₂` over `K` of degree prime to `p` carries a `G_K`-stable subgroup `C` of order `p` of
`E₁(Kˢ)[p]` into a `G_K`-stable subgroup `C'` of order `p` of `E₂(Kˢ)[p]`, then `φ_C' = φ_C`.
A change of variables is an isogeny of degree one (`TauCeti.Isogeny.degree_variableChangeIsogeny`),
so the kernel character depends only on the `K`-isomorphism class of the pair `(W₁, C)`. -/
theorem weierstrassCurveKernelCharacter_eq_of_coprime (hφp : φ.degree.Coprime p)
    (hCC' : ∀ P ∈ C, (ofIsogeny φ).torsionCoeffMap p P ∈ C') (σ : AbsoluteGaloisGroup K) :
    W₂.kernelCharacter C' hC' hC'p σ = W₁.kernelCharacter C hC hCp σ :=
  W₁.kernelCharacter_eq_of_map_smul_eq C hC hCp C' hC' hC'p
    (φ.torsionCoeffMap_injective hφp).injOn hCC' fun P _ ↦ torsionCoeffMap_smul σ P

/-- **The quotient character is invariant under isogenies of degree prime to `p`**: if an isogeny
`φ : W₁ → W₂` over `K` of degree prime to `p`, with `p` invertible in `K`, carries a `G_K`-stable
subgroup `C` of order `p` of `E₁(Kˢ)[p]` into a `G_K`-stable subgroup `C'` of order `p` of
`E₂(Kˢ)[p]`, then `ψ_C' = ψ_C`. In particular `ψ_C` depends only on the `K`-isomorphism class of
the pair `(W₁, C)`. -/
theorem weierstrassCurveQuotientCharacter_eq_of_coprime (hφp : φ.degree.Coprime p)
    (hCC' : ∀ P ∈ C, (ofIsogeny φ).torsionCoeffMap p P ∈ C') (σ : AbsoluteGaloisGroup K) :
    W₂.quotientCharacter C' hC' hp hC'p σ = W₁.quotientCharacter C hC hp hCp σ :=
  W₁.quotientCharacter_eq_of_map_smul_eq C hC hCp C' hC' hC'p hp hp
    (φ.torsionCoeffMap_injective hφp) hCC' fun P ↦ torsionCoeffMap_smul σ P

end Invariance

/-! ### Base change -/

section BaseChange

variable {L : Type*} [Field L] [Algebra K L] (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
  (hpL : IsUnit (p : L))

/-- Applying `τ` to coordinates carries the kernel of `φ` on `E₁(Kˢ)[n]` into the kernel of its
base change `φ_L` on `E₁(Lˢ)[n]`. -/
private theorem torsionCoeffBaseChange_mem_kerTorsionCoeff {n : ℕ} {P : W₁.TorsionCoeff n}
    (hP : P ∈ (ofIsogeny φ).kerTorsionCoeff n) :
    W₁.torsionCoeffBaseChange τ n P ∈ (ofIsogeny (φ.baseChange L)).kerTorsionCoeff n := by
  rw [Hom.mem_kerTorsionCoeff, coe_torsionCoeffBaseChange,
    pointCoeffMap_baseChange_pointCoeffBaseChange, Hom.mem_kerTorsionCoeff.1 hP, map_zero]

/-- **The kernel character of a base change is the restriction of the kernel character.** For a
field extension `L/K` and a `K`-embedding `τ : Kˢ → Lˢ`, the kernel character of the base change
`φ_L` of `φ` is that of `φ` composed with the map `G_L → G_K` along `τ`: applying `τ` to
coordinates carries the kernel of `φ` on `E₁(Kˢ)` injectively and equivariantly into the kernel of
`φ_L` on `E₁(Lˢ)`. For a completion `K_v` of a global field `K`, this is the restriction of `φ_C` to
a decomposition group at `v`. -/
theorem kernelCharacter_baseChange (g : AbsoluteGaloisGroup L) :
    (φ.baseChange L).kernelCharacter (φ.degree_baseChange.trans hφ) hpL g =
      φ.kernelCharacter hφ hp (absoluteGaloisGroupMap τ g) := by
  rw [kernelCharacter_def, kernelCharacter_def]
  exact W₁.kernelCharacter_baseChange _ _ _ τ _ _ _
    (fun _ ↦ φ.torsionCoeffBaseChange_mem_kerTorsionCoeff τ) g

/-- **The quotient character of a base change is the restriction of the quotient character**,
along the map `G_L → G_K` induced by a `K`-embedding `τ : Kˢ → Lˢ`: applying `τ` to coordinates
is an injective equivariant map `E₁(Kˢ)[p] → E₁(Lˢ)[p]` carrying the kernel of `φ` into the kernel
of `φ_L`, so `WeierstrassCurve.quotientCharacter_baseChange` applies. -/
theorem quotientCharacter_baseChange (g : AbsoluteGaloisGroup L) :
    (φ.baseChange L).quotientCharacter (φ.degree_baseChange.trans hφ) hpL g =
      φ.quotientCharacter hφ hp (absoluteGaloisGroupMap τ g) := by
  rw [quotientCharacter_def, quotientCharacter_def]
  exact W₁.quotientCharacter_baseChange _ _ _ τ _ _ _ hp hpL
    (fun _ ↦ φ.torsionCoeffBaseChange_mem_kerTorsionCoeff τ) g

/-- **The base change of the dual exchanges the local characters**: the kernel character of the
base change of `φ̂` to `L` is the quotient character of the base change of `φ`. -/
theorem kernelCharacter_baseChange_dual :
    (φ.dual.baseChange L).kernelCharacter
        (φ.dual.degree_baseChange.trans (φ.degree_dual.trans hφ)) hpL =
      (φ.baseChange L).quotientCharacter (φ.degree_baseChange.trans hφ) hpL := by
  -- `p` is invertible in `K` as it is in `L`, and any embedding `Kˢ → Lˢ` computes both sides.
  have hp : IsUnit (p : K) := (isUnit_map_iff (algebraMap K L) _).1 (by rwa [map_natCast])
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  refine MonoidHom.ext fun g ↦ ?_
  rw [φ.dual.kernelCharacter_baseChange (φ.degree_dual.trans hφ) hp τ,
    φ.kernelCharacter_dual hφ hp,
    φ.quotientCharacter_baseChange hφ hp τ]

/-- **The base change of the dual exchanges the local characters**: the quotient character of the
base change of `φ̂` to `L` is the kernel character of the base change of `φ`. -/
theorem quotientCharacter_baseChange_dual :
    (φ.dual.baseChange L).quotientCharacter
        (φ.dual.degree_baseChange.trans (φ.degree_dual.trans hφ)) hpL =
      (φ.baseChange L).kernelCharacter (φ.degree_baseChange.trans hφ) hpL := by
  -- `p` is invertible in `K` as it is in `L`, and any embedding `Kˢ → Lˢ` computes both sides.
  have hp : IsUnit (p : K) := (isUnit_map_iff (algebraMap K L) _).1 (by rwa [map_natCast])
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  refine MonoidHom.ext fun g ↦ ?_
  rw [φ.dual.quotientCharacter_baseChange (φ.degree_dual.trans hφ) hp τ,
    φ.quotientCharacter_dual hφ hp,
    φ.kernelCharacter_baseChange hφ hp τ]

end BaseChange

/-! ### Invariance under isomorphisms of isogeny diagrams -/

namespace DiagramIso

variable {W₁' W₂' W₁'' W₂'' : WeierstrassCurve K} [W₁'.IsElliptic] [W₂'.IsElliptic]
  {φ : Isogeny W₁.toAffine W₂.toAffine} {φ' : Isogeny W₁'.toAffine W₂'.toAffine}

omit hp' in
/-- The domain isomorphism of `e : DiagramIso φ φ'` maps `ker φ` into `ker φ'` on `n`-torsion
over `Kˢ`. -/
private theorem torsionCoeffMap_domIsogeny_mem_kerTorsionCoeff (e : DiagramIso φ φ') {n : ℕ}
    {P : W₁.TorsionCoeff n} (hP : P ∈ (ofIsogeny φ).kerTorsionCoeff n) :
    (ofIsogeny e.domIsogeny).torsionCoeffMap n P ∈ (ofIsogeny φ').kerTorsionCoeff n := by
  rw [Hom.mem_kerTorsionCoeff] at hP ⊢
  rw [Hom.coe_torsionCoeffMap, ← DistribMulActionHom.comp_apply, ← Hom.pointCoeffMap_comp,
    Hom.ofIsogeny_comp_ofIsogeny, ← e.codIsogeny_comp, ← Hom.ofIsogeny_comp_ofIsogeny,
    Hom.pointCoeffMap_comp, DistribMulActionHom.comp_apply, hP, map_zero]

omit hp' in
/-- **An isomorphism of isogeny diagrams identifies their `n`-torsion kernels**: `e.domIsogeny`
restricts to an isomorphism `E₁(Kˢ)[n][φ] ≃+ E₁'(Kˢ)[n][φ']` commuting with the Galois action
(`TauCeti.Isogeny.DiagramIso.kerTorsionCoeffEquiv_smul`). -/
def kerTorsionCoeffEquiv (e : DiagramIso φ φ') (n : ℕ) :
    (ofIsogeny φ).kerTorsionCoeff n ≃+ (ofIsogeny φ').kerTorsionCoeff n where
  toFun P := ⟨(ofIsogeny e.domIsogeny).torsionCoeffMap n P,
    e.torsionCoeffMap_domIsogeny_mem_kerTorsionCoeff P.property⟩
  invFun P := ⟨(ofIsogeny e.symm.domIsogeny).torsionCoeffMap n P,
    e.symm.torsionCoeffMap_domIsogeny_mem_kerTorsionCoeff P.property⟩
  left_inv P := Subtype.ext <| by
    dsimp only
    rw [← AddMonoidHom.comp_apply, ← Hom.torsionCoeffMap_comp, Hom.ofIsogeny_comp_ofIsogeny,
      e.domIsogeny_symm_comp, ← Hom.id_def, Hom.torsionCoeffMap_id, AddMonoidHom.id_apply]
  right_inv P := Subtype.ext <| by
    dsimp only
    rw [← AddMonoidHom.comp_apply, ← Hom.torsionCoeffMap_comp, Hom.ofIsogeny_comp_ofIsogeny,
      e.domIsogeny_comp_symm, ← Hom.id_def, Hom.torsionCoeffMap_id, AddMonoidHom.id_apply]
  map_add' P Q := Subtype.ext (map_add _ _ _)

omit hp' in
/-- The underlying map of `kerTorsionCoeffEquiv` is `e.domIsogeny` on `n`-torsion. -/
@[simp]
theorem coe_kerTorsionCoeffEquiv (e : DiagramIso φ φ') (n : ℕ)
    (P : (ofIsogeny φ).kerTorsionCoeff n) :
    (e.kerTorsionCoeffEquiv n P : W₁'.TorsionCoeff n) =
      (ofIsogeny e.domIsogeny).torsionCoeffMap n P :=
  (rfl)

omit hp' in
/-- The underlying map of `(kerTorsionCoeffEquiv e n).symm` is `e.symm.domIsogeny` on
`n`-torsion. -/
@[simp]
theorem coe_kerTorsionCoeffEquiv_symm (e : DiagramIso φ φ') (n : ℕ)
    (P : (ofIsogeny φ').kerTorsionCoeff n) :
    ((e.kerTorsionCoeffEquiv n).symm P : W₁.TorsionCoeff n) =
      (ofIsogeny e.symm.domIsogeny).torsionCoeffMap n P :=
  (rfl)

omit hp' in
/-- **The kernel identification `kerTorsionCoeffEquiv` commutes with the Galois action.** -/
@[simp]
theorem kerTorsionCoeffEquiv_smul (e : DiagramIso φ φ') (n : ℕ) (σ : AbsoluteGaloisGroup K)
    (P : (ofIsogeny φ).kerTorsionCoeff n) :
    e.kerTorsionCoeffEquiv n
        ⟨σ • (P : W₁.TorsionCoeff n), Hom.smul_mem_kerTorsionCoeff σ P.property⟩ =
      ⟨σ • (e.kerTorsionCoeffEquiv n P : W₁'.TorsionCoeff n),
        Hom.smul_mem_kerTorsionCoeff σ (e.kerTorsionCoeffEquiv n P).property⟩ :=
  Subtype.ext (Hom.torsionCoeffMap_smul σ (P : W₁.TorsionCoeff n))

omit hp' in
/-- The identity diagram isomorphism acts as the identity on `n`-torsion kernels. -/
@[simp]
theorem kerTorsionCoeffEquiv_refl (φ : Isogeny W₁.toAffine W₂.toAffine) (n : ℕ) :
    (DiagramIso.refl φ).kerTorsionCoeffEquiv n = AddEquiv.refl _ :=
  AddEquiv.ext fun P ↦ Subtype.ext <| by
    rw [coe_kerTorsionCoeffEquiv, domIsogeny_refl, ← Hom.id_def, Hom.torsionCoeffMap_id,
      AddMonoidHom.id_apply, AddEquiv.refl_apply]

omit hp' in
/-- Inverting a diagram isomorphism inverts the identification of `n`-torsion kernels. -/
@[simp]
theorem kerTorsionCoeffEquiv_symm (e : DiagramIso φ φ') (n : ℕ) :
    e.symm.kerTorsionCoeffEquiv n = (e.kerTorsionCoeffEquiv n).symm :=
  AddEquiv.ext fun _ ↦ rfl

omit hp' in
/-- Composing diagram isomorphisms composes the identifications of `n`-torsion kernels. -/
@[simp]
theorem kerTorsionCoeffEquiv_trans [W₁''.IsElliptic] [W₂''.IsElliptic]
    {φ'' : Isogeny W₁''.toAffine W₂''.toAffine}
    (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') (n : ℕ) :
    (e₁.trans e₂).kerTorsionCoeffEquiv n =
      (e₁.kerTorsionCoeffEquiv n).trans (e₂.kerTorsionCoeffEquiv n) :=
  AddEquiv.ext fun P ↦ Subtype.ext <| by
    rw [coe_kerTorsionCoeffEquiv, domIsogeny_trans, ← Hom.ofIsogeny_comp_ofIsogeny,
      Hom.torsionCoeffMap_comp, AddMonoidHom.comp_apply, AddEquiv.trans_apply,
      coe_kerTorsionCoeffEquiv, coe_kerTorsionCoeffEquiv]

/-- **Isomorphic prime-degree isogenies have the same kernel character.** -/
theorem kernelCharacter_eq (e : DiagramIso φ φ') (hφ : φ.degree = p) (hp : IsUnit (p : K)) :
    φ'.kernelCharacter (e.degree_eq.symm.trans hφ) hp = φ.kernelCharacter hφ hp :=
  MonoidHom.ext fun σ ↦ by
    rw [kernelCharacter_def, kernelCharacter_def]
    exact e.domIsogeny.weierstrassCurveKernelCharacter_eq_of_coprime _ _ _ _ _ _
      (by rw [e.degree_domIsogeny]; exact Nat.coprime_one_left p)
      (fun _ hP ↦ e.torsionCoeffMap_domIsogeny_mem_kerTorsionCoeff hP) σ

/-- **Isomorphic prime-degree isogenies have the same quotient character.** -/
theorem quotientCharacter_eq (e : DiagramIso φ φ') (hφ : φ.degree = p) (hp : IsUnit (p : K)) :
    φ'.quotientCharacter (e.degree_eq.symm.trans hφ) hp = φ.quotientCharacter hφ hp :=
  MonoidHom.ext fun σ ↦ by
    rw [quotientCharacter_def, quotientCharacter_def]
    exact e.domIsogeny.weierstrassCurveQuotientCharacter_eq_of_coprime hp _ _ _ _ _ _
      (by rw [e.degree_domIsogeny]; exact Nat.coprime_one_left p)
      (fun _ hP ↦ e.torsionCoeffMap_domIsogeny_mem_kerTorsionCoeff hP) σ

end DiagramIso

end TauCeti.Isogeny
