/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finmap

/-!
# Keys of a mapped association multiset

Mapping an association multiset `s : Multiset (Σ a, β a)` entrywise by `Sigma.map f g` maps its
keys by `f` (`Multiset.keys_map_sigmaMap`). When `f` is injective, the image therefore again has
no duplicate keys (`Multiset.NodupKeys.map_sigmaMap`), so the entries of a finite map, transported
along an injective map of keys and maps of values, are the entries of a finite map. These are the
multiset forms of `List.map₂_keys` and `List.NodupKeys.map₁`.
-/

public section

namespace Multiset

variable {α α' : Type*} {β : α → Type*} {β' : α' → Type*}

/-- Mapping an association multiset by `Sigma.map f g` maps its keys by `f`. -/
@[simp]
theorem keys_map_sigmaMap (f : α → α') (g : ∀ a, β a → β' (f a)) (s : Multiset (Sigma β)) :
    (s.map (Sigma.map f g)).keys = s.keys.map f := by
  simp only [keys, map_map]
  rfl

/-- Mapping an association multiset without duplicate keys by `Sigma.map f g`, for an injective
`f`, gives an association multiset without duplicate keys. -/
theorem NodupKeys.map_sigmaMap {s : Multiset (Sigma β)} (h : s.NodupKeys) {f : α → α'}
    (hf : Function.Injective f) (g : ∀ a, β a → β' (f a)) : (s.map (Sigma.map f g)).NodupKeys :=
  Multiset.nodup_keys.1 (keys_map_sigmaMap f g s ▸ h.nodup_keys.map hf)

end Multiset
