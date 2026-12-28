/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Operators
public import TauCeti.RepresentationTheory.Crystal.Basis.DirectSum
import TauCeti.Algebra.DirectSum.Submodule

/-!
# Crystal bases of direct sums of modules over a quantized enveloping algebra

Let `V_a` be modules over `U = QuantizedEnvelopingAlgebra D q` with crystal bases `(L_a, B_a)` for
Lusztig's operators, or for Kashiwara's operators, at some simple roots. These operators commute
with `U`-linear maps, so on `⨁ V_a` they act on each summand by the operators of the summand. Hence
`⨁ L_a`, with the union of the images of the `B_a`, is a crystal basis of `⨁ V_a`. The number of
summands can be infinite, and the modules need only be integrable along the simple roots in
question.

The local ring of the crystal bases is arbitrary, so the statement for Kashiwara's operators applies
at `q = 0` and the one for Lusztig's operators at `q = ∞`.

## Main results

* `TauCeti.IsCrystalBasis.directSum_lusztig`, `TauCeti.IsCrystalBasis.directSum_kashiwara`: direct
  sums of crystal bases of `U`-modules.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open _root_.DirectSum TauCeti.DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι κ S X Y K O : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  [DecidableEq S] {D : CartanDatum ι X Y} {q : K} {V : S → Type*} [∀ a, AddCommGroup (V a)]
  [∀ a, Module K (V a)] [∀ a, Module (QuantizedEnvelopingAlgebra D q) (V a)]
  [∀ a, IsScalarTower K (QuantizedEnvelopingAlgebra D q) (V a)] [CommRing O] [IsLocalRing O]
  [Algebra O K] [IsFractionRing O K] [∀ a, Module O (V a)] [∀ a, IsScalarTower O K (V a)]
  {L : ∀ a, Submodule O (V a)} {B : ∀ a, Set (V a)} {g : κ → ι}
  {hM : ∀ a k, IsIntegrableAlong D q (V a) {g k}}
  {hgen : ∀ k, IsGenericQuantumParameter (q ^ D.symmetrizer (g k))}

/-- **Direct sums of crystal bases, for Lusztig's operators.** Let `K` be the fraction field of the
local ring `O`, let the `V_a` be integrable along the simple roots `g k`, with `q_(g k)` generic,
and let `(L_a, B_a)` be crystal bases of the `V_a` for Lusztig's operators at the `g k`. Then
`⨁ L_a` with the union of the images of the `B_a` is a crystal basis of `⨁ V_a`. -/
theorem _root_.TauCeti.IsCrystalBasis.directSum_lusztig
    (h : ∀ a, IsCrystalBasis (fun k => lusztigF D q (V a) (g k) (hM a k) (hgen k))
      (fun k => lusztigE D q (V a) (g k) (hM a k) (hgen k)) (weightSpace D q (V a)) (L a) (B a)) :
    IsCrystalBasis
      (fun k => lusztigF D q (⨁ a, V a) (g k) (.directSum fun a => hM a k) (hgen k))
      (fun k => lusztigE D q (⨁ a, V a) (g k) (.directSum fun a => hM a k) (hgen k))
      (weightSpace D q (⨁ a, V a)) (piSubmodule L) (⋃ a, lof K S V a '' B a) := by
  -- The inclusion of a summand is also linear over `U`.
  have hlof (a : S) (x : V a) :
      lof K S V a x = lof (QuantizedEnvelopingAlgebra D q) S V a x := lof_eq_lof _ _ a x
  refine IsCrystalBasis.directSum h (fun k a v => ?_) (fun k a v => ?_) fun a μ v hv => ?_
  · simpa only [hlof] using (map_lusztigF (hM a k) (hgen k) (.directSum fun a => hM a k)
      (lof (QuantizedEnvelopingAlgebra D q) S V a) v).symm
  · simpa only [hlof] using (map_lusztigE (hM a k) (hgen k) (.directSum fun a => hM a k)
      (lof (QuantizedEnvelopingAlgebra D q) S V a) v).symm
  · rw [hlof]
    exact map_mem_weightSpace (lof (QuantizedEnvelopingAlgebra D q) S V a) hv

/-- **Direct sums of crystal bases, for Kashiwara's operators.** Let `K` be the fraction field of
the local ring `O`, let the `V_a` be integrable along the simple roots `g k`, with `q_(g k)`
generic, and let `(L_a, B_a)` be crystal bases of the `V_a` for Kashiwara's operators at the `g k`.
Then `⨁ L_a` with the union of the images of the `B_a` is a crystal basis of `⨁ V_a`. -/
theorem _root_.TauCeti.IsCrystalBasis.directSum_kashiwara
    (h : ∀ a, IsCrystalBasis (fun k => kashiwaraF D q (V a) (g k) (hM a k) (hgen k))
      (fun k => kashiwaraE D q (V a) (g k) (hM a k) (hgen k)) (weightSpace D q (V a)) (L a)
      (B a)) :
    IsCrystalBasis
      (fun k => kashiwaraF D q (⨁ a, V a) (g k) (.directSum fun a => hM a k) (hgen k))
      (fun k => kashiwaraE D q (⨁ a, V a) (g k) (.directSum fun a => hM a k) (hgen k))
      (weightSpace D q (⨁ a, V a)) (piSubmodule L) (⋃ a, lof K S V a '' B a) := by
  -- The inclusion of a summand is also linear over `U`.
  have hlof (a : S) (x : V a) :
      lof K S V a x = lof (QuantizedEnvelopingAlgebra D q) S V a x := lof_eq_lof _ _ a x
  refine IsCrystalBasis.directSum h (fun k a v => ?_) (fun k a v => ?_) fun a μ v hv => ?_
  · simpa only [hlof] using (map_kashiwaraF (hM a k) (hgen k) (.directSum fun a => hM a k)
      (lof (QuantizedEnvelopingAlgebra D q) S V a) v).symm
  · simpa only [hlof] using (map_kashiwaraE (hM a k) (hgen k) (.directSum fun a => hM a k)
      (lof (QuantizedEnvelopingAlgebra D q) S V a) v).symm
  · rw [hlof]
    exact map_mem_weightSpace (lof (QuantizedEnvelopingAlgebra D q) S V a) hv

end TauCeti.QuantizedEnvelopingAlgebra
