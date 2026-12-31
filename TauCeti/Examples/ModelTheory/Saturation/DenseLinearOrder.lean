/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Order
import TauCeti.ModelTheory.Saturation.DenseLinearOrder

/-!
# Saturation of the rational order

In the pure order language the rationals realize every complete one-type over finitely many
parameters.
-/

open FirstOrder FirstOrder.Language
open scoped Cardinal

example :
    letI := orderStructure ℚ
    Language.order.IsSaturated (ℵ₀ : Cardinal.{0}) ℚ :=
  letI := orderStructure ℚ
  isSaturated_aleph0_of_dlo ℚ
