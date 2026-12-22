/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# The smooth representation of the finite points of a pair

Let `E` be a CM field with Weil data, `s`, `s′` sign vectors on `n`, `n′` and `a`, `b` automorphic
characters of `U(1)`. The Weil representation `ω_{a,b}` of the pair
(`TauCeti.WeilData.pairWeilRep`), restricted to the finite points `G_f(s) × G_f(s′)`, preserves the
finite part of the space of data, the span of the finite Heisenberg translates of the vacuum. This
file defines the representation of the finite points on the finite part and shows that it is
smooth.

## Main definitions

* `TauCeti.WeilData.finitePairWeilRep`: the representation of the finite points on the finite part.

## Main results

* `TauCeti.WeilData.pairWeilRep_ofFinite_mem_finitePart`: the finite points preserve the finite
  part.
* `TauCeti.WeilData.isSmooth_finitePairWeilRep`: every vector of the finite part has an open
  stabiliser.

## Attribution

Adapted from `New.pairWeilFinite` in `src/Lib/Weil/CompactLift/ThetaKernelDefs.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0),
which descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section
noncomputable section

open TauCeti.GlobalNumberFields.HeckeCharacter NumberField

namespace TauCeti.WeilData

open adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **The finite points preserve the finite part**: `ω_{a,b}((1, k), (1, k′)) f` lies in the finite
part of the space of data if `f` does. -/
theorem pairWeilRep_ofFinite_mem_finitePart (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') {f : W.spaceOfData (pairSigns s' s)}
    (hf : f ∈ W.finitePart (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k') f ∈
      W.finitePart (pairSigns s' s) := by
  rw [pairWeilRep_apply, ← ofFinite_finitePart_onHom_ofFinite]
  exact Submodule.smul_mem _ _ (W.dataWeilRep_ofFinite_mem_finitePart h₄ h₇ _ hf)

variable (s s') in
/-- The representation of the finite points `G_f(s) × G_f(s′)` on the finite part of the space of
data, `(k, k′) ↦ ω_{a,b}((1, k), (1, k′))`. -/
def finitePairWeilRep :
    Representation ℂ (finiteAdelicUnitaryGroup E n × finiteAdelicUnitaryGroup E n')
      (W.finitePart (pairSigns s' s)) where
  toFun p := (W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s p.1, ofFinite E s' p.2)).restrict
    fun _ hf ↦ W.pairWeilRep_ofFinite_mem_finitePart a b h₄ h₇ p.1 p.2 hf
  map_one' := by
    ext f : 2
    simp [← Prod.one_eq_mk]
  map_mul' p q := by
    ext f : 2
    simp [← Prod.mk_mul_mk]

/-- `finitePairWeilRep` acts by `ω_{a,b}` at the finite points. -/
@[simp]
theorem coe_finitePairWeilRep_apply
    (p : finiteAdelicUnitaryGroup E n × finiteAdelicUnitaryGroup E n')
    (f : W.finitePart (pairSigns s' s)) :
    (W.finitePairWeilRep s s' a b h₄ h₇ p f : W.spaceOfData (pairSigns s' s)) =
      W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s p.1, ofFinite E s' p.2) f :=
  (rfl)

/-- **The representation of the finite points on the finite part is smooth.** -/
theorem isSmooth_finitePairWeilRep : (W.finitePairWeilRep s s' a b h₄ h₇).IsSmooth where
  isOpen_stabilizer f := by
    obtain ⟨K, K', hK⟩ := W.exists_openSubgroup_pairWeilRep_ofFinite_eq_self a b h₄ h₇ f.property
    refine Subgroup.isOpen_mono (H₁ := (K.prod K').toSubgroup)
      (fun p hp ↦ Representation.mem_stabilizer.2 (Subtype.ext ?_)) (K.prod K').isOpen
    exact hK p.1 hp.1 p.2 hp.2

end TauCeti.WeilData
