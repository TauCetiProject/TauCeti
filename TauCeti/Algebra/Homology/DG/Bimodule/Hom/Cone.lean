/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.Cone
public import TauCeti.Algebra.Homology.DG.Bimodule.Hom.Composition

/-!
# Cochains out of the mapping cone of DG bimodules

Let `f : M ⟶ N` be a morphism of DG bimodules, with mapping cone `cone f`
(`TauCeti.DGBimoduleCat.cone`), whose carrier is `M[1] × N` with differential
`(x, y) ↦ (-d x, f x + d y)`, and let `P` be a DG bimodule. A degree-`p` cochain `F : cone f → P`
is determined by its restrictions to the two summands: a degree-`p` cochain `h : N → P`, and a
cochain `g : M → P` of degree `p - 1`, since the shift of `M` lowers degrees by one. This
identification is `TauCeti.DGBimoduleCat.coneCochainsEquiv`. In these coordinates the
differential of cochains is

```text
δ(h, g) = (δh, δg - (-1)^p h ∘ f),
```

so the Hom complex out of the cone is, up to sign conventions, the mapping cone of restriction
along `f`, shifted by one. This is how the Hom complex out of a resolution presented as a cone,
such as the small bimodule resolution of a semifree DG algebra, is computed from the Hom complexes
out of its two terms.

For cochain complexes in a preadditive category, Mathlib describes cochains out of a mapping cone
in the same way (`CochainComplex.mappingCone.descCochain` and
`CochainComplex.mappingCone.δ_descCochain`). DG bimodules are graded modules with a differential
rather than homological complexes, and their cochains carry the Koszul sign of the left action, so
that description does not apply to them directly.

## Main definitions

* `TauCeti.DGBimoduleCat.coneCochainsEquiv`: cochains out of the cone as pairs of cochains out of
  its two summands.

## Main results

* `TauCeti.DGBimoduleCat.coneCochainsEquiv_differential_fst` and
  `TauCeti.DGBimoduleCat.coneCochainsEquiv_differential_snd_apply`: the differential of cochains
  out of the cone in these coordinates.

## References

* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. (4) 27 (1994), 63--102,
  Sections 1.2 and 2.1, for Hom complexes and mapping cones of DG modules.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti.DGBimoduleCat

universe uR uA uB uM uP

variable {R : Type uR} {A : Type uA} {B : Type uB} [CommRing R] [Ring A] [Ring B]
  [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {M N : DGBimoduleCat.{uR, uA, uB, uM} hA hB}

/-- The bimodule cochain given by an additive map which raises degrees by `p`, commutes with the
right action and satisfies the signed left-action law. -/
private def cochainMk {X Y : DGBimoduleCat.{uR, uA, uB, uM} hA hB} {p : ℤ} (g : X → Y)
    (hadd : ∀ x x' : X, g (x + x') = g x + g x')
    (hr : ∀ (b : Bᵐᵒᵖ) (x : X), g (b • x) = b • g x)
    (hg : ∀ {q : ℤ} {x : X}, x ∈ X.grading q → g x ∈ Y.grading (q + p))
    (hl : ∀ {r : ℤ} {a : A}, a ∈ 𝒜 r → ∀ x : X, g (a • x) = (p * r).negOnePow • (a • g x)) :
    dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := X.grading) (𝒩 := Y.grading) p :=
  ⟨⟨{ toFun := g, map_add' := hadd, map_smul' := hr },
    dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ hg hx)⟩,
    dgBimoduleCochains.mem_iff.2 fun ha x ↦ hl ha x⟩

variable (f : M ⟶ N)

/-! ### The summands of the cone as cochains -/

/-- On the cone, a sign acts componentwise. -/
private theorem cone_units_smul (u : ℤˣ) (z : cone f) :
    u • z = ((u • z.1 : M.shift 1), u • z.2) :=
  (rfl)

/-- The inclusion `y ↦ (0, y)` of the target summand into the cone, the closed degree-`0` cochain
of the morphism `TauCeti.DGBimoduleCat.coneInclusion`. -/
private noncomputable def coneInrCochain :
    dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := N.grading) (𝒩 := (cone f).grading) 0 :=
  (dgBimoduleHomLinearEquivZeroCocycles N.isDGBimodule (cone f).isDGBimodule
    (coneInclusion f)).val

private theorem coneInrCochain_apply (y : N) :
    (coneInrCochain f).val.val y = ((0 : M.shift 1), y) :=
  (dgBimoduleHomLinearEquivZeroCocycles_apply N.isDGBimodule (cone f).isDGBimodule
    (coneInclusion f) y).trans (coneInclusion_apply f y)

/-- The inclusion `x ↦ (x, 0)` of the source summand into the cone, a cochain of degree `-1`:
its source is not shifted. -/
private noncomputable def coneInlCochain :
    dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := M.grading) (𝒩 := (cone f).grading) (-1) :=
  cochainMk (Y := cone f) (fun x ↦ ((M.shiftEquiv 1).symm x, (0 : N)))
    (fun x x' ↦ Prod.ext (map_add _ x x') (add_zero 0).symm)
    (fun b x ↦ by
      rw [cone_smul_right]
      refine Prod.ext ((M.shiftEquiv 1).injective ?_) (smul_zero b).symm
      simp only [shiftEquiv_smul_right, LinearEquiv.apply_symm_apply])
    (fun {q} {x} hx ↦ (mem_cone_grading_iff f).2 ⟨by
      rw [← shiftEquiv_mem_grading_iff, LinearEquiv.apply_symm_apply,
        show q + -1 + 1 = q by ring]
      exact hx, Submodule.zero_mem _⟩)
    (fun {r} {a} ha x ↦ by
      rw [cone_units_smul, cone_smul_left]
      refine Prod.ext ((M.shiftEquiv 1).injective ?_) (by simp)
      simp only [LinearEquiv.apply_symm_apply, map_zsmul_unit, shiftEquiv_smul_left,
        InternalGrading.koszulTwistAlgEquiv_apply_of_mem 𝒜 1 ha, smul_assoc, smul_smul]
      rw [← Int.negOnePow_add, show -1 * r + 1 * r = 0 by ring, Int.negOnePow_zero, one_smul])

private theorem coneInlCochain_apply (x : M) :
    (coneInlCochain f).val.val x = ((M.shiftEquiv 1).symm x, (0 : N)) :=
  (rfl)

/-- The projection `z ↦ z.2` of the cone onto its target summand, a cochain of degree `0`. -/
private noncomputable def coneSndCochain :
    dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := (cone f).grading) (𝒩 := N.grading) 0 :=
  cochainMk (X := cone f) (fun z ↦ z.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun {q} {z} hz ↦ by rw [add_zero]; exact ((mem_cone_grading_iff f).1 hz).2)
    (fun {r} {a} _ z ↦ by rw [zero_mul, Int.negOnePow_zero, one_smul, cone_smul_left])

private theorem coneSndCochain_apply (z : cone f) : (coneSndCochain f).val.val z = z.2 :=
  (rfl)

/-- The projection `z ↦ z.1` of the cone onto its source summand, read in the unshifted source,
a cochain of degree `1`. -/
private noncomputable def coneFstCochain :
    dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := (cone f).grading) (𝒩 := M.grading) 1 :=
  cochainMk (X := cone f) (fun z ↦ M.shiftEquiv 1 z.1) (fun z z' ↦ map_add _ z.1 z'.1)
    (fun b z ↦ shiftEquiv_smul_right M 1 b z.1)
    (fun {q} {z} hz ↦ (M.shiftEquiv_mem_grading_iff 1 q z.1).2 ((mem_cone_grading_iff f).1 hz).1)
    (fun {r} {a} ha z ↦ by
      rw [cone_smul_left, shiftEquiv_smul_left,
        InternalGrading.koszulTwistAlgEquiv_apply_of_mem 𝒜 1 ha, smul_assoc])

private theorem coneFstCochain_apply (z : cone f) :
    (coneFstCochain f).val.val z = M.shiftEquiv 1 z.1 :=
  (rfl)

/-! ### The equivalence -/

variable (P : DGBimoduleCat.{uR, uA, uB, uP} hA hB)

/-- The cochain `(x, y) ↦ g x + h y` out of the cone with coordinates `(h, g)`; the inverse of
`TauCeti.DGBimoduleCat.coneCochainsEquiv`. -/
private noncomputable def coneCochainsOfPair (p : ℤ)
    (hg : dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := N.grading) (𝒩 := P.grading) p ×
      dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := M.grading) (𝒩 := P.grading) (p - 1)) :
    dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := (cone f).grading) (𝒩 := P.grading) p :=
  dgBimoduleCochains.comp hg.1 (coneSndCochain f) (add_zero p) +
    dgBimoduleCochains.comp hg.2 (coneFstCochain f) (by ring)

private theorem coneCochainsOfPair_apply (p : ℤ)
    (hg : dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := N.grading) (𝒩 := P.grading) p ×
      dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := M.grading) (𝒩 := P.grading) (p - 1))
    (z : cone f) :
    (coneCochainsOfPair f P p hg).val.val z =
      hg.2.val.val (M.shiftEquiv 1 z.1) + hg.1.val.val z.2 := by
  simp only [coneCochainsOfPair, Submodule.coe_add, LinearMap.add_apply,
    dgBimoduleCochains.comp_apply, coneSndCochain_apply, coneFstCochain_apply, add_comm]

/-- **Cochains out of a mapping cone.** Restriction to the two summands identifies the degree-`p`
cochains from the cone of `f : M ⟶ N` to `P` with the pairs `(h, g)` of a degree-`p` cochain
`h : N → P` and a degree-`(p - 1)` cochain `g : M → P`; the pair `(h, g)` corresponds to the
cochain `(x, y) ↦ g x + h y`. The differential in these coordinates is computed by
`TauCeti.DGBimoduleCat.coneCochainsEquiv_differential_fst` and
`TauCeti.DGBimoduleCat.coneCochainsEquiv_differential_snd_apply`. -/
noncomputable def coneCochainsEquiv (p : ℤ) :
    dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := (cone f).grading) (𝒩 := P.grading) p ≃ₗ[R]
      dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := N.grading) (𝒩 := P.grading) p ×
        dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := M.grading) (𝒩 := P.grading) (p - 1) where
  toFun F := (dgBimoduleCochains.comp F (coneInrCochain f) (add_zero p),
    dgBimoduleCochains.comp F (coneInlCochain f) (by ring))
  map_add' F F' := by simp only [dgBimoduleCochains.add_comp, Prod.mk_add_mk]
  map_smul' c F := by simp only [dgBimoduleCochains.smul_comp, RingHom.id_apply, Prod.smul_mk]
  invFun := coneCochainsOfPair f P p
  left_inv F := by
    ext z
    simp only [coneCochainsOfPair_apply, dgBimoduleCochains.comp_apply, coneInrCochain_apply,
      coneInlCochain_apply, LinearEquiv.symm_apply_apply, ← map_add]
    exact congrArg F.val.val (Prod.fst_add_snd z)
  right_inv hg := by
    refine Prod.ext ?_ ?_ <;> ext x <;>
      simp only [coneCochainsOfPair_apply, dgBimoduleCochains.comp_apply, coneInrCochain_apply,
        coneInlCochain_apply, LinearEquiv.apply_symm_apply, map_zero, add_zero, zero_add]

variable {f P}

/-- The first coordinate of a cochain out of the cone is its restriction to the target summand. -/
@[simp]
theorem coneCochainsEquiv_apply_fst_apply {p : ℤ}
    (F : dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := (cone f).grading) (𝒩 := P.grading) p)
    (y : N) :
    (coneCochainsEquiv f P p F).1.val.val y = F.val.val ((0 : M.shift 1), y) := by
  exact (dgBimoduleCochains.comp_apply F (coneInrCochain f) (add_zero p) y).trans
    (congrArg _ (coneInrCochain_apply f y))

/-- The second coordinate of a cochain out of the cone is its restriction to the source summand,
read in the unshifted source. -/
@[simp]
theorem coneCochainsEquiv_apply_snd_apply {p : ℤ}
    (F : dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := (cone f).grading) (𝒩 := P.grading) p)
    (x : M) :
    (coneCochainsEquiv f P p F).2.val.val x = F.val.val ((M.shiftEquiv 1).symm x, 0) := by
  exact (dgBimoduleCochains.comp_apply F (coneInlCochain f) (by ring) x).trans
    (congrArg _ (coneInlCochain_apply f x))

/-- The cochain out of the cone with coordinates `(h, g)` is `(x, y) ↦ g x + h y`. -/
@[simp]
theorem coneCochainsEquiv_symm_apply_apply {p : ℤ}
    (hg : dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := N.grading) (𝒩 := P.grading) p ×
      dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := M.grading) (𝒩 := P.grading) (p - 1))
    (z : cone f) :
    ((coneCochainsEquiv f P p).symm hg).val.val z =
      hg.2.val.val (M.shiftEquiv 1 z.1) + hg.1.val.val z.2 :=
  coneCochainsOfPair_apply f P p hg z

/-! ### The differential -/

/-- **The differential on the target coordinate** of cochains out of a cone is the differential
of cochains out of the target. -/
theorem coneCochainsEquiv_differential_fst {p : ℤ}
    (F : dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := (cone f).grading) (𝒩 := P.grading) p) :
    (coneCochainsEquiv f P (p + 1)
        (dgBimoduleCochains.differential (hM := (cone f).isDGBimodule) (hN := P.isDGBimodule)
          p F)).1 =
      dgBimoduleCochains.differential (hM := N.isDGBimodule) (hN := P.isDGBimodule) p
        (coneCochainsEquiv f P p F).1 := by
  ext y
  simp only [coneCochainsEquiv_apply_fst_apply, dgBimoduleCochains.differential_apply,
    cone_differential_apply, map_zero, zero_add]

/-- **The differential on the source coordinate** of cochains out of a cone: if a degree-`p`
cochain has coordinates `(h, g)`, then its differential has source coordinate
`δg - (-1)^p h ∘ f`, that is `x ↦ d (g x) + (-1)^p g (d x) - (-1)^p h (f x)`. -/
theorem coneCochainsEquiv_differential_snd_apply {p : ℤ}
    (F : dgBimoduleCochains (B := B) (𝒜 := 𝒜) (ℳ := (cone f).grading) (𝒩 := P.grading) p)
    (x : M) :
    (coneCochainsEquiv f P (p + 1)
        (dgBimoduleCochains.differential (hM := (cone f).isDGBimodule) (hN := P.isDGBimodule)
          p F)).2.val.val x =
      P.differential ((coneCochainsEquiv f P p F).2.val.val x) +
        p.negOnePow • (coneCochainsEquiv f P p F).2.val.val (M.differential x) -
        p.negOnePow • (coneCochainsEquiv f P p F).1.val.val (f x) := by
  have hz : (cone f).differential (((M.shiftEquiv 1).symm x, 0) : cone f) =
      ((M.shiftEquiv 1).symm (-M.differential x), 0) + ((0 : M.shift 1), f x) := by
    rw [cone_differential_apply, map_zero, add_zero, LinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ (zero_add _).symm
    rw [Prod.fst_add, add_zero]
    apply (M.shiftEquiv 1).injective
    rw [shiftEquiv_one_differential, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [coneCochainsEquiv_apply_snd_apply, coneCochainsEquiv_apply_fst_apply,
    dgBimoduleCochains.differential_apply, hz, map_add, smul_add, map_neg]
  have hneg : (-(M.shiftEquiv 1).symm (M.differential x), (0 : N)) =
      -((M.shiftEquiv 1).symm (M.differential x), (0 : N)) :=
    Prod.ext rfl neg_zero.symm
  rw [hneg, map_neg, smul_neg]
  abel

end TauCeti.DGBimoduleCat
