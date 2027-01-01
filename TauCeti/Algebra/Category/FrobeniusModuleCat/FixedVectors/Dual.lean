/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.LocalRing

/-!
# Fixed vectors of the dual of a linearized Frobenius module

Let `(S, σ)` be a commutative ring with an endomorphism, `c : A →+* S` an injective ring
homomorphism with image the fixed ring `S^{σ = 1}`, and `M` a finite projective linearized Frobenius
module over `(S, σ)`, with dual `M^∨` (`TauCeti.FrobeniusModuleCat.dual`). A fixed linear form `f`
takes a fixed vector `x` to an element `f x` of `S^{σ = 1}`, since `σ (f x) = F^∨ f (F x) = f x`.
This gives the `A`-bilinear **pairing of fixed vectors**
`(M^∨)^{F = 1} × M^{F = 1} → A`, `(f, x) ↦ c⁻¹ (f x)`
(`TauCeti.FrobeniusModuleCat.fixedVectorsDualPairing`).

If `M` has a basis of fixed vectors, the dual basis is a basis of fixed vectors of `M^∨`, and the
pairing is perfect: `(M^∨)^{F = 1} → (M^{F = 1})^∨` is bijective. By Lang's theorem this holds over
a complete local ring with algebraically closed residue field and a lift of a power of Frobenius,
for instance for étale `φ`-modules over `W(k)` with `k` algebraically closed. Without a basis of
fixed vectors the pairing need not be perfect: for `S = A = ℤ`, `σ = id` and `F` the swap of the
coordinates of `ℤ²`, both modules of fixed vectors are spanned by the diagonal vectors, which pair
to `2`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.fixedVectorsDualPairing`: the pairing
  `(M^∨)^{F = 1} → (M^{F = 1})^∨`.

## Main results

* `TauCeti.FrobeniusModuleCat.map_fixedVectorsDualPairing_apply`: `c ⟨f, x⟩ = f x`.
* `TauCeti.FrobeniusModuleCat.fixedVectorsDualPairing_bijective`: the pairing is perfect when `M`
  has a basis of fixed vectors.
* `TauCeti.FrobeniusModuleCat.fixedVectorsDualPairing_bijective_of_residue_eq_pow`: the pairing is
  perfect over a complete local ring with algebraically closed residue field and a lift of a power
  of Frobenius.

## References

* J.-M. Fontaine, *Représentations p-adiques des corps locaux I*, in *The Grothendieck
  Festschrift II*, Progr. Math. 87, Birkhäuser, 1990, §A.1.2.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1 and Definition 1.5.4.
-/

public section

noncomputable section

open CategoryTheory Function Module

universe v u

namespace TauCeti.FrobeniusModuleCat

variable {A : Type v} {S : Type u} [CommRing A] [CommRing S] {σ : S →+* S} {c : A →+* S}
  (hc : ∀ a, σ (c a) = c a) (M : FrobeniusModuleCat σ)
  [Module.Finite S M.carrier] [Module.Projective S M.carrier]

/-- The value `f x` of a fixed linear form `f` at a fixed vector `x` is fixed by `σ`. It is
written `Module.Dual.eval S M x f`, because the carrier of `M.dual` is the module of linear forms
only by unfolding `FrobeniusModuleCat.dual`. -/
theorem frobenius_eval_fixedVectorsι (x : (fixedVectors c hc).obj M)
    (y : (fixedVectors c hc).obj M.dual) :
    σ (Module.Dual.eval S M.carrier (M.fixedVectorsι c hc x) (M.dual.fixedVectorsι c hc y)) =
      Module.Dual.eval S M.carrier (M.fixedVectorsι c hc x) (M.dual.fixedVectorsι c hc y) := by
  have hy := M.dual.frobenius_fixedVectorsι c hc y
  rw [frobenius_dual] at hy
  -- `σ (f x) = F^∨ f (F x) = f x` for the fixed vectors `f = F^∨ f` and `x = F x`.
  exact (M.dualFrobenius_apply_frobenius _ _).symm.trans
    (congrArg₂ (fun (f : Module.Dual S M.carrier) m ↦ f m) hy (M.frobenius_fixedVectorsι c hc x))

variable {hc} in
/-- The value in `A` of a fixed linear form at a fixed vector: `c⁻¹ (f x)`. -/
private def fixedVectorsDualPairingAux (hfix : ∀ s, σ s = s → s ∈ c.range)
    (y : (fixedVectors c hc).obj M.dual) (x : (fixedVectors c hc).obj M) : A :=
  (hfix _ (M.frobenius_eval_fixedVectorsι hc x y)).choose

private theorem map_fixedVectorsDualPairingAux (hfix : ∀ s, σ s = s → s ∈ c.range)
    (y : (fixedVectors c hc).obj M.dual) (x : (fixedVectors c hc).obj M) :
    c (M.fixedVectorsDualPairingAux hfix y x) =
      Module.Dual.eval S M.carrier (M.fixedVectorsι c hc x) (M.dual.fixedVectorsι c hc y) :=
  (hfix _ (M.frobenius_eval_fixedVectorsι hc x y)).choose_spec

variable (hinj : Injective c) (hfix : ∀ s, σ s = s → s ∈ c.range)

/-- The **pairing of fixed vectors** `(M^∨)^{F = 1} → (M^{F = 1})^∨`: a fixed linear form `f` on
`M` and a fixed vector `x` pair to the element `c⁻¹ (f x)` of `A`, for `c : A →+* S` injective with
image the fixed ring `S^{σ = 1}`. -/
def fixedVectorsDualPairing :
    (fixedVectors c hc).obj M.dual →ₗ[A] Module.Dual A ((fixedVectors c hc).obj M) :=
  -- The four linearity conditions hold after applying the injective map `c`. The carrier of
  -- `M.dual` is the module of linear forms by definition, so they are closed with `exact`.
  LinearMap.mk₂' A A (M.fixedVectorsDualPairingAux hfix)
    (fun y y' x ↦ hinj <| by
      rw [map_add, map_fixedVectorsDualPairingAux, map_fixedVectorsDualPairingAux,
        map_fixedVectorsDualPairingAux, map_add]
      exact map_add _ _ _)
    (fun a y x ↦ hinj <| by
      rw [smul_eq_mul, map_mul, map_fixedVectorsDualPairingAux, map_fixedVectorsDualPairingAux,
        map_smulₛₗ]
      exact map_smul _ _ _)
    (fun y x x' ↦ hinj <| by
      rw [map_add, map_fixedVectorsDualPairingAux, map_fixedVectorsDualPairingAux,
        map_fixedVectorsDualPairingAux, map_add, map_add]
      rfl)
    (fun a y x ↦ hinj <| by
      rw [smul_eq_mul, map_mul, map_fixedVectorsDualPairingAux, map_fixedVectorsDualPairingAux,
        map_smulₛₗ, map_smul]
      rfl)

/-- The pairing of fixed vectors is the pairing of `M^∨` with `M`: `c ⟨f, x⟩ = f x`. -/
@[simp]
theorem map_fixedVectorsDualPairing_apply (y : (fixedVectors c hc).obj M.dual)
    (x : (fixedVectors c hc).obj M) :
    c (M.fixedVectorsDualPairing hc hinj hfix y x) =
      Module.Dual.eval S M.carrier (M.fixedVectorsι c hc x) (M.dual.fixedVectorsι c hc y) :=
  M.map_fixedVectorsDualPairingAux hc hfix y x

/-- **Duality of fixed vectors.** If `M` has a basis of fixed vectors, the pairing of fixed vectors
is perfect: `(M^∨)^{F = 1} → (M^{F = 1})^∨` is bijective. The dual basis of the basis of fixed
vectors is a basis of fixed vectors of `M^∨`, and it is carried to the dual basis. -/
theorem fixedVectorsDualPairing_bijective {ι : Type*} (b : Basis ι S M.carrier)
    (hb : ∀ i, M.frobenius (b i) = b i) : Bijective (M.fixedVectorsDualPairing hc hinj hfix) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · -- Over the zero ring, `A` is zero too, and so are all the modules.
    have : Subsingleton A := hinj.subsingleton
    have := Module.subsingleton A ((fixedVectors c hc).obj M.dual)
    have := Module.subsingleton A (Module.Dual A ((fixedVectors c hc).obj M))
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have : Finite ι := Module.Finite.finite_basis b
  classical
  obtain ⟨t, ht⟩ := exists_basis_fixedVectors hc b hinj hfix hb
  obtain ⟨t', ht'⟩ := exists_basis_fixedVectors (M := M.dual) hc
    (b.dualBasis : Basis ι S M.dual.carrier) hinj hfix fun i ↦ by
      rw [frobenius_dual]
      exact M.dualFrobenius_dualBasis b hb i
  have h : M.fixedVectorsDualPairing hc hinj hfix =
      (t'.equiv t.dualBasis (Equiv.refl ι)).toLinearMap :=
    t'.ext fun i ↦ t.ext fun j ↦ hinj <| by
      rw [map_fixedVectorsDualPairing_apply, ht, ht']
      -- The basis `t'` is indexed by the dual basis of `b`, whose vectors are linear forms on `M`
      -- by definition of `M.dual`.
      refine (b.dualBasis_apply_self i j).trans ?_
      rw [LinearEquiv.coe_toLinearMap, Basis.equiv_apply, Equiv.refl_apply,
        Basis.dualBasis_apply_self]
      split_ifs <;> simp
  rw [h]
  exact (t'.equiv t.dualBasis (Equiv.refl ι)).bijective

section LocalRing

open IsLocalRing

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  {p f : ℕ} [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)] {φ : O →+* O}
  (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
  (N : FrobeniusModuleCat φ) [Module.Finite O N.carrier] [Module.Projective O N.carrier]
  {c : A →+* O} (hc : ∀ a, φ (c a) = c a) (hinj : Injective c) (hfix : ∀ s, φ s = s → s ∈ c.range)

include h𝔪 hf hφ

/-- **Duality of fixed vectors over a complete local ring.** Over a complete local ring `O` with
finitely generated maximal ideal, algebraically closed residue field of characteristic `p` and a
lift `φ` of the `p ^ f`-power Frobenius, `f ≠ 0`, the pairing `(N^∨)^{F = 1} → (N^{F = 1})^∨` of a
finite projective linearized Frobenius module `N` is bijective. -/
theorem fixedVectorsDualPairing_bijective_of_residue_eq_pow :
    Bijective (N.fixedVectorsDualPairing hc hinj hfix) :=
  have ⟨b, hb⟩ := N.exists_basis_frobenius_eq h𝔪 hf hφ
  N.fixedVectorsDualPairing_bijective hc hinj hfix b hb

end LocalRing

end TauCeti.FrobeniusModuleCat
