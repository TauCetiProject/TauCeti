/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Ramsey.Rado.Decidable
-- Kernel reduction needs the body of the Gauss–Jordan sweep.
import all TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

/-!
# Testing the decision procedure for Rado's columns condition

In both matrices the first two columns cancel, and they form the only possible first
nonempty block. The third column in the first matrix is half the first column. Changing
one entry in the second matrix takes it outside the span of the first two.
-/

example : (!![2, -2, 1; 4, -4, 2] : Matrix (Fin 2) (Fin 3) ℚ).IsPartitionRegular := by
  decide +kernel

example : ¬ (!![2, -2, 1; 4, -4, 3] : Matrix (Fin 2) (Fin 3) ℚ).ColumnsCondition := by
  decide +kernel
