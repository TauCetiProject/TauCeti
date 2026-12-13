/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.BitString.Pairing
public import TauCeti.Computability.TuringMachine.BitPrinter.Counts

/-!
# Printing self-delimiting bit strings

Bit substitution and concatenation give polynomial-time printers for the canonical
delimiter and pairing of words.
-/

public section

namespace TauCeti.BitPrinter

variable {V : Type} {f g : (V → List Bool) → List Bool}

/-- Delimit the word produced by a printer. -/
theorem IsPoly.delim (hf : IsPoly f) : IsPoly (fun X => BitString.delim (f X)) := by
  simpa only [BitString.delim_eq_flatMap] using
    (hf.flatMap (fun b => [true, b])).append (isPoly_const [false])

/-- Print the canonical pair of two printable words. -/
theorem IsPoly.pair (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun X => BitString.pair (f X) (g X)) := by
  simpa only [BitString.pair_def] using hf.delim.append hg

end TauCeti.BitPrinter

namespace TauCeti.BitString

/-- A finite stack machine delimits a word in polynomial time. -/
theorem isPolyTime_delim : Computability.IsPolyTime delim :=
  (BitPrinter.isPoly_arg ()).delim.isPolyTime

end TauCeti.BitString
