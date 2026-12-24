/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.RepresentationTheory.Coset
public import TauCeti.RepresentationTheory.HeckeOperator.Label

/-!
# Vectors with a label at a split place

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` the finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup E ι`), `ρ` a representation of `G_f` on an `A`-module `W`, and
`w` a split finite place (`w.conjPlace ≠ w`), with ring of integers `𝒪_w`, residue field `k_w`
and the embedding `ι_w : GL_n(E_w) → G_f` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`).

For `Ξ : GL_n(k_w) → A`, a vector `v` **has the label `Ξ` at `w`**
(`Representation.HasSplitLabelAt ρ w hw v Ξ`) if `ρ ∘ ι_w` fixes `v` on the kernel of the
reduction `GL_n(𝒪_w) → GL_n(k_w)`, and the vector

`∑_{x ∈ GL_n(k_w)} conj(Ξ(x)) · ρ(ι_w(ℓ(x))) v`

is nonzero, where `ℓ(x) ∈ GL_n(𝒪_w)` is a lift of `x`. The coefficients `A` carry a `Star`, standing
for complex conjugation. For functions `f : G_f → M` with `G_f` acting by right translation (for
instance the algebraic modular forms, inside `Representation.coind`), `ρ(ι_w(ℓ(x))) f` is the
translate `g ↦ f(g · ι_w(ℓ(x)))`. Given the fixing condition the sum does not depend on the lift:
the definition asks for one lift, and `Representation.hasSplitLabelAt_iff` and
`Representation.hasSplitLabelAt_iff_forall` read the condition off any lift.

## Main definitions

* `Representation.splitLabelSum ρ w hw Ξ ℓ v`: the sum above, for a map `ℓ` choosing the lifts.
* `Representation.HasSplitLabelAt ρ w hw v Ξ`: `v` has the label `Ξ` at the split place `w`.

## Main results

* `Representation.splitLabelSum_congr_lift`: for `v` fixed by the kernel of reduction, the sum
  does not depend on the lift.
* `Representation.hasSplitLabelAt_iff`, `Representation.hasSplitLabelAt_iff_forall`: `v` has the
  label `Ξ` exactly when it is fixed by the kernel of reduction and the sum built with a given
  lift, respectively with every lift, is nonzero.
* `Representation.splitLabelSum_eq_labelSum`, `Representation.hasSplitLabelAt_iff_hasLabel`: the
  sum is a label sum (`Representation.labelSum`) of `ρ ∘ ι_w` for `x ↦ conj(Ξ(x⁻¹))`, and a label at
  `w` is a label (`Representation.HasLabel`) of `ρ ∘ ι_w` along the reduction. The lemmas on lifts,
  `ne_zero` and `map` are derived from those of `Representation.HasLabel`.
* `Representation.hasSplitLabelAt_iff_of_mem_splitSphericalVectors`: a vector spherical at `w` has
  the label `Ξ` exactly when `(∑_x conj(Ξ(x))) · v ≠ 0`.
* `Representation.HasSplitLabelAt.ne_zero`, `Representation.HasSplitLabelAt.smul`,
  `Representation.HasSplitLabelAt.map`, `Representation.HasSplitLabelAt.apply_of_mem_supportedOn`:
  a vector with a label is nonzero, and labels pass to scalar multiples by non-zero-divisors, along
  injective intertwiners of `ρ ∘ ι_w`, and to translates by elements trivial at `{w, conj w}`.

## References

The definition follows `New.HasLabel` of [ShortProof], grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/GaloisRep/Main/Defs.lean`, there for the right regular representation on functions
and with a lift chosen by `Function.surjInv`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Matrix IsLocalRing
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {A W : Type*} [CommSemiring A] [Star A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (finiteAdelicUnitaryGroup E ι) W) (w : HeightOneSpectrum (𝓞 E))
  (hw : w.conjPlace ≠ w)

/-- The vector `∑_{x ∈ GL_n(k_w)} conj(Ξ(x)) · ρ(ι_w(ℓ(x))) v`, for a map
`ℓ : GL_n(k_w) → GL_n(𝒪_w)` choosing the lifts. -/
def splitLabelSum (Ξ : GL ι (ResidueField (w.adicCompletionIntegers E)) → A)
    (ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E))
    (v : W) : W :=
  ∑ᶠ x, star (Ξ x) • ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
    (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) (ℓ x))) v

/-- A vector `v` **has the label `Ξ` at the split place `w`** if `ρ(ι_w(k)) v = v` for every `k`
in the kernel of the reduction `GL_n(𝒪_w) → GL_n(k_w)`, and for some lift
`ℓ : GL_n(k_w) → GL_n(𝒪_w)` the vector `∑_{x ∈ GL_n(k_w)} conj(Ξ(x)) · ρ(ι_w(ℓ(x))) v`
(`Representation.splitLabelSum`) is nonzero. By `Representation.hasSplitLabelAt_iff`, any lift may
then be used. -/
def HasSplitLabelAt (v : W) (Ξ : GL ι (ResidueField (w.adicCompletionIntegers E)) → A) : Prop :=
  (∀ k : GL ι (w.adicCompletionIntegers E), GeneralLinearGroup.map (residue _) k = 1 →
    ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
      (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v) ∧
  ∃ ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E),
    (∀ x, GeneralLinearGroup.map (residue _) (ℓ x) = x) ∧ ρ.splitLabelSum w hw Ξ ℓ v ≠ 0

variable {ρ w hw} {v : W} {Ξ : GL ι (ResidueField (w.adicCompletionIntegers E)) → A}

/-- The defining formula of `Representation.splitLabelSum`. -/
theorem splitLabelSum_def
    (ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E)) :
    ρ.splitLabelSum w hw Ξ ℓ v = ∑ᶠ x, star (Ξ x) • ρ (ofSplitPlace E ι w hw
      (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))
        (ℓ x))) v := by
  rw [splitLabelSum]

/-- The split label sum is the label sum (`Representation.labelSum`) of `ρ ∘ ι_w` on `GL_n(𝒪_w)`
for `x ↦ conj(Ξ(x⁻¹))`. -/
theorem splitLabelSum_eq_labelSum
    (ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E)) :
    ρ.splitLabelSum w hw Ξ ℓ v = labelSum (ρ.comp ((ofSplitPlace E ι w hw).comp
      (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)))))
      (fun x ↦ star (Ξ x⁻¹)) ℓ v := by
  simp only [splitLabelSum_def, labelSum_def, inv_inv, MonoidHom.coe_comp, Function.comp_apply]

/-- `v` has the label `Ξ` at `w` exactly when it has the label `x ↦ conj(Ξ(x⁻¹))`
(`Representation.HasLabel`) for `ρ ∘ ι_w` on `GL_n(𝒪_w)` along the reduction
`GL_n(𝒪_w) → GL_n(k_w)`. -/
theorem hasSplitLabelAt_iff_hasLabel :
    ρ.HasSplitLabelAt w hw v Ξ ↔ HasLabel (ρ.comp ((ofSplitPlace E ι w hw).comp
      (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)))))
      (GeneralLinearGroup.map (residue (w.adicCompletionIntegers E))) (fun x ↦ star (Ξ x⁻¹)) v := by
  simp only [HasSplitLabelAt, hasLabel_def, splitLabelSum_eq_labelSum, MonoidHom.coe_comp,
    Function.comp_apply]

/-- **The label sum does not depend on the lift.** If `ρ ∘ ι_w` fixes `v` on the kernel of
reduction, any two lifts `ℓ`, `ℓ'` give the same sum. -/
theorem splitLabelSum_congr_lift
    (hinv : ∀ k : GL ι (w.adicCompletionIntegers E), GeneralLinearGroup.map (residue _) k = 1 →
      ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
        (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v)
    {ℓ ℓ' : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E)}
    (hℓ : ∀ x, GeneralLinearGroup.map (residue _) (ℓ x) = x)
    (hℓ' : ∀ x, GeneralLinearGroup.map (residue _) (ℓ' x) = x) :
    ρ.splitLabelSum w hw Ξ ℓ v = ρ.splitLabelSum w hw Ξ ℓ' v := by
  simp only [splitLabelSum_eq_labelSum]
  exact labelSum_congr_lift hinv hℓ hℓ'

/-- `v` has the label `Ξ` at `w` exactly when `ρ ∘ ι_w` fixes `v` on the kernel of reduction and,
for any given lift `ℓ`, the label sum built with `ℓ` is nonzero. -/
theorem hasSplitLabelAt_iff
    {ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E)}
    (hℓ : ∀ x, GeneralLinearGroup.map (residue _) (ℓ x) = x) :
    ρ.HasSplitLabelAt w hw v Ξ ↔
      (∀ k : GL ι (w.adicCompletionIntegers E), GeneralLinearGroup.map (residue _) k = 1 →
        ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
          (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v) ∧
      ρ.splitLabelSum w hw Ξ ℓ v ≠ 0 := by
  simp only [hasSplitLabelAt_iff_hasLabel, hasLabel_iff hℓ, splitLabelSum_eq_labelSum,
    MonoidHom.coe_comp, Function.comp_apply]

/-- `v` has the label `Ξ` at `w` exactly when `ρ ∘ ι_w` fixes `v` on the kernel of reduction and
the label sum built with every lift is nonzero. -/
theorem hasSplitLabelAt_iff_forall :
    ρ.HasSplitLabelAt w hw v Ξ ↔
      (∀ k : GL ι (w.adicCompletionIntegers E), GeneralLinearGroup.map (residue _) k = 1 →
        ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
          (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v) ∧
      ∀ ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E),
        (∀ x, GeneralLinearGroup.map (residue _) (ℓ x) = x) → ρ.splitLabelSum w hw Ξ ℓ v ≠ 0 := by
  simp only [hasSplitLabelAt_iff_hasLabel, hasLabel_iff_forall (GeneralLinearGroup.map_surjective
    _ residue_surjective), splitLabelSum_eq_labelSum, MonoidHom.coe_comp, Function.comp_apply]

/-- A vector with a label at `w` is fixed by `ρ ∘ ι_w` on the kernel of reduction. -/
theorem HasSplitLabelAt.apply_ofSplitPlace_eq (hv : ρ.HasSplitLabelAt w hw v Ξ)
    {k : GL ι (w.adicCompletionIntegers E)} (hk : GeneralLinearGroup.map (residue _) k = 1) :
    ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
      (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v :=
  hv.left k hk

/-- **Labels of spherical vectors.** A vector spherical at `w` has the label `Ξ` exactly when
`(∑_{x ∈ GL_n(k_w)} conj(Ξ(x))) · v ≠ 0`. -/
theorem hasSplitLabelAt_iff_of_mem_splitSphericalVectors (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.HasSplitLabelAt w hw v Ξ ↔ (∑ᶠ x, star (Ξ x)) • v ≠ 0 := by
  have hfix (k : GL ι (w.adicCompletionIntegers E)) : ρ (ofSplitPlace E ι w hw
      (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) _) k)) v = v :=
    (mem_splitSphericalVectors_iff hw).mp hv _
      ((ofSplitPlace_mem_sphericalSubgroup_iff hw).mpr ⟨k, rfl⟩)
  have hsurj := GeneralLinearGroup.map_surjective (n := ι) (residue (w.adicCompletionIntegers E))
    residue_surjective
  rw [hasSplitLabelAt_iff (Function.rightInverse_surjInv hsurj), splitLabelSum,
    finsum_smul' (Set.toFinite _)]
  simp only [hfix, implies_true, true_and]

/-- A vector with a label is nonzero. -/
theorem HasSplitLabelAt.ne_zero (hv : ρ.HasSplitLabelAt w hw v Ξ) : v ≠ 0 :=
  (hasSplitLabelAt_iff_hasLabel.mp hv).ne_zero

/-- Pushing a vector with label `Ξ` along an injective linear map intertwining `ρ ∘ ι_w` and
`ρ' ∘ ι_w` gives a vector with label `Ξ`. -/
theorem HasSplitLabelAt.map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E ι) W'} (L : W →ₗ[A] W')
    (hL : ∀ (x : GL ι (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E ι w hw x) y) = ρ' (ofSplitPlace E ι w hw x) (L y))
    (hLinj : Function.Injective L) (hv : ρ.HasSplitLabelAt w hw v Ξ) :
    ρ'.HasSplitLabelAt w hw (L v) Ξ :=
  hasSplitLabelAt_iff_hasLabel.mpr <|
    (hasSplitLabelAt_iff_hasLabel.mp hv).map L (fun _ y ↦ hL _ y) hLinj

/-- A scalar multiple `c • v`, with `c` not a zero divisor on `W`, of a vector with label `Ξ` has
label `Ξ`. -/
theorem HasSplitLabelAt.smul (hv : ρ.HasSplitLabelAt w hw v Ξ) {c : A} (hc : IsSMulRegular W c) :
    ρ.HasSplitLabelAt w hw (c • v) Ξ :=
  hv.map (c • LinearMap.id) (fun x y ↦ (map_smul (ρ _) c y).symm)
    fun _ _ h ↦ hc (by simpa using h)

/-- A translate `ρ(g) v`, with `g` trivial at `w` and `conj w`, of a vector with label `Ξ` has
label `Ξ`. -/
theorem HasSplitLabelAt.apply_of_mem_supportedOn {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (hv : ρ.HasSplitLabelAt w hw v Ξ) : ρ.HasSplitLabelAt w hw (ρ g v) Ξ :=
  hv.map (ρ g) (apply_ofSplitPlace_comm hw hg) fun y z h ↦ by
    simpa using congrArg (ρ g⁻¹) h

end Representation
