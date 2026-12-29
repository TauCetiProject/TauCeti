/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.BitString.Unary
public import TauCeti.Computability.Primrec.List

/-!
# Primitive recursiveness of unary bit-string encoding

This file shows that the unary block encoder `TauCeti.BitString.unaryBlock`, the sequence encoder
`TauCeti.BitString.unaryEncode`, and the left-to-right scanner `TauCeti.BitString.decodeUnary`
(along with its step function `TauCeti.BitString.decodeUnaryStep`) are primitive recursive.

## Main results

* `TauCeti.BitString.primrec_unaryBlock`: `unaryBlock` is primitive recursive.
* `TauCeti.BitString.primrec_unaryEncode`: `unaryEncode` is primitive recursive.
* `TauCeti.BitString.primrec₂_decodeUnaryStep`: `decodeUnaryStep` is primitive recursive.
* `TauCeti.BitString.primrec_decodeUnary`: `decodeUnary` is primitive recursive.
-/

public section

namespace TauCeti.BitString

/-- `unaryBlock` is primitive recursive. -/
theorem primrec_unaryBlock : Primrec unaryBlock :=
  (Primrec.list_append.comp (Primrec.list_replicate.comp Primrec.id (Primrec.const true))
    (Primrec.const [false])).of_eq fun a => (unaryBlock_def a).symm

/-- `unaryEncode` is primitive recursive. -/
theorem primrec_unaryEncode : Primrec unaryEncode :=
  (Primrec.list_flatMap Primrec.id (primrec_unaryBlock.comp Primrec.snd).to₂).of_eq fun σ =>
    (unaryEncode_def σ).symm

/-- `decodeUnaryStep` is primitive recursive. -/
theorem primrec₂_decodeUnaryStep : Primrec₂ decodeUnaryStep :=
  (Primrec.cond Primrec.snd
    ((Primrec.fst.comp Primrec.fst).pair (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
    ((Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.const []))).pair (Primrec.const 0))).to₂.of_eq
    fun ⟨_, _⟩ b => by cases b <;> simp

/-- `decodeUnary` is primitive recursive. -/
theorem primrec_decodeUnary : Primrec decodeUnary :=
  (Primrec.list_foldl Primrec.id (Primrec.const ([], 0))
    (primrec₂_decodeUnaryStep.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun bs => (decodeUnary_def bs).symm

end TauCeti.BitString
