/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Cokernels of a lifted relation map

Let `q : B ⟶ Q` be a cokernel of `b : R ⟶ B`, let `f : F ⟶ Q` be a map and let `p : U ⟶ F` be an
epimorphism. If `l : U ⟶ B` lifts `p ≫ f` along `q`, then a cokernel `r` of `f` gives a cokernel
`q ≫ r` of the map `R ⨿ U ⟶ B` induced by `b` and `l`
(`TauCeti.isColimitCokernelCoforkOfLift`).

When `B` is a module of generators, `b` its relations and `U` generates `F`, this adjoins the
lifted generators of `F` to the relations of `Q`, giving a presentation of the cokernel of `f`.
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {F U R B : C} {b : R ⟶ B} {q : CokernelCofork b} {f : F ⟶ q.pt} {r : CokernelCofork f}
  {c : BinaryCofan R U} {l : U ⟶ B}

/-- The map `R ⨿ U ⟶ B` induced by `b` and a lift `l` of `p ≫ f` is killed by `q.π ≫ r.π`. -/
theorem desc_comp_π_comp_π_eq_zero_of_lift (hc : IsColimit c) {p : U ⟶ F}
    (hl : l ≫ q.π = p ≫ f) :
    BinaryCofan.IsColimit.desc hc b l ≫ q.π ≫ r.π = 0 := by
  apply BinaryCofan.IsColimit.hom_ext hc
  · simp [reassoc_of% q.condition]
  · simp [reassoc_of% hl, r.condition]

/-- If `q` is a cokernel of `b`, `p` is an epimorphism, `l` lifts `p ≫ f` along `q` and `r` is a
cokernel of `f`, then `q.π ≫ r.π` is a cokernel of the map `R ⨿ U ⟶ B` induced by `b` and `l`. -/
def isColimitCokernelCoforkOfLift (p : U ⟶ F) [Epi p] (hc : IsColimit c) (hq : IsColimit q)
    (hr : IsColimit r) (hl : l ≫ q.π = p ≫ f) :
    IsColimit (CokernelCofork.ofπ (f := BinaryCofan.IsColimit.desc hc b l) (q.π ≫ r.π)
      (desc_comp_π_comp_π_eq_zero_of_lift hc hl)) :=
  have : Epi q.π := Cofork.IsColimit.epi hq
  have : Epi r.π := Cofork.IsColimit.epi hr
  CokernelCofork.IsColimit.ofπ' _ _ fun t ht ↦
    let m := CokernelCofork.IsColimit.desc' hq t (by simpa using c.inl ≫= ht)
    have hlt : l ≫ t = 0 := by simpa using c.inr ≫= ht
    have hf : f ≫ m.val = 0 := (cancel_epi p).1 (by simp [← reassoc_of% hl, m.property, hlt])
    let n := CokernelCofork.IsColimit.desc' hr m.val hf
    ⟨n.val, by simp [n.property, m.property]⟩

end TauCeti
