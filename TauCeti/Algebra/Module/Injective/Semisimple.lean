/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Modules over a semisimple ring are injective

Every module over a semisimple ring is injective, in particular every module over a division ring
or field. This module registers Mathlib's `Module.injective_of_isSemisimpleRing` as a low-priority
instance.
-/

public section

universe u v

/-- **Every module over a semisimple ring is injective.** -/
instance (priority := low) Module.Injective.of_isSemisimpleRing (R : Type u) [Ring R]
    [IsSemisimpleRing R] (M : Type v) [AddCommGroup M] [Module R M] : Module.Injective R M :=
  Module.injective_of_isSemisimpleRing R M
