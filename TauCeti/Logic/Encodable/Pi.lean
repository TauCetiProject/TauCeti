/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Encodable.Pi

/-!
# Encoding of finite tuples

This file relates the `Encodable.finArrow` encoding of finite tuples `Fin n → α` (which agrees
definitionally with `Primcodable.finArrow.toEncodable`) to the list encoding of `List.ofFn`.
-/

public section

namespace TauCeti

/-- The `Encodable.finArrow` encoding of a finite tuple `v : Fin n → α` (which is definitionally
equal to `Primcodable.finArrow.toEncodable`) agrees with `Encodable.encode` on `List.ofFn v`. -/
theorem encode_finArrow_eq_encode_ofFn {α : Type*} [Encodable α] {n : ℕ} (v : Fin n → α) :
    @Encodable.encode (Fin n → α) Encodable.finArrow v =
      Encodable.encode (List.ofFn v) :=
  (Encodable.encode_ofEquiv (Equiv.vectorEquivFin α n).symm v).trans <|
    (Encodable.Subtype.encode_eq (List.Vector.ofFn v)).trans
      (congrArg Encodable.encode (List.Vector.toList_ofFn v))

end TauCeti
