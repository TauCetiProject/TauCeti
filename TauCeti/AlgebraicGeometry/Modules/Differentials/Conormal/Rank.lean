/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal.Tower
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Sequence
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-!
# The rank of the conormal sheaf in a smooth tower

Let `i : X ⟶ P` and `j : X ⟶ Q` be immersions with ideals `I` and `J`, and let `p : Q ⟶ P` be a
smooth morphism with `j ≫ p = i`. By the short exact sequence
`0 ⟶ I/I² ⟶ J/J² ⟶ j^* Ω_{Q/P} ⟶ 0`, if `I/I²` is finite locally free, for instance if `i` is a
regular immersion, then so is `J/J²`. If moreover `p` is smooth of relative dimension `r` and `I/I²`
has rank `c`, then `J/J²` has rank `c + r`. No base scheme is needed for this. The same holds when
`P` and `Q` are smooth over `Spec R` of relative dimensions `n` and `n + r`, and `p` is a smooth
morphism over `Spec R`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isFiniteLocallyFree_conormal_of_comp_eq`: the conormal sheaf in a
  smooth tower is finite locally free.
* `AlgebraicGeometry.Scheme.Hom.isVectorBundleOfRank_conormal_of_comp_eq`: its rank, for `p` smooth
  of relative dimension `r`, and
  `AlgebraicGeometry.Scheme.Hom.isVectorBundleOfRank_conormal_of_add_eq`: its rank, for
  `P` and `Q` smooth over `Spec R` of relative dimensions `n` and `n + r`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open AlgebraicGeometry.Scheme.Modules (isVectorBundleOfRank)

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable {X P Q : Scheme.{u}} {p : Q ⟶ P} [Smooth p] {i : X ⟶ P} {j : X ⟶ Q} [IsImmersion i]
  [IsImmersion j]

/-- Let `i = j ≫ p` for immersions `i : X ⟶ P` and `j : X ⟶ Q` and a smooth morphism `p : Q ⟶ P`.
The conormal sheaf of `j` is finite locally free when that of `i` is. -/
theorem isFiniteLocallyFree_conormal_of_comp_eq
    (hi : Scheme.Modules.isFiniteLocallyFree X i.conormalModule) (h : j ≫ p = i) :
    Scheme.Modules.isFiniteLocallyFree X j.conormalModule := by
  -- The conormal sequence is stated over a base ring; every scheme is a scheme over `Spec ℤ`.
  let : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  let : Q.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from Q⟩
  have : p.IsOver (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.hom_ext _ _⟩
  exact (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact
    (shortExact_conormalHom (ULift.{u} ℤ) h) hi (Scheme.Modules.isFiniteLocallyFree_pullback j
      (isFiniteLocallyFree_cokernel_cotangentMap (ULift.{u} ℤ) p))

/-- The rank of the conormal sheaf in a smooth tower, from the rank of the pullback of
`Ω_{Q/P}`. -/
private theorem isVectorBundleOfRank_conormal_of_cokernel (R : Type u) [CommRing R]
    [P.Over (Spec (.of R))] [Q.Over (Spec (.of R))] [p.IsOver (Spec (.of R))] {c r : ℕ}
    (hi : isVectorBundleOfRank X c i.conormalModule) (h : j ≫ p = i)
    (hr : isVectorBundleOfRank X r
      ((Scheme.Modules.pullback j).obj (cokernel (cotangentMap R p)))) :
    isVectorBundleOfRank X (c + r) j.conormalModule := by
  rw [← FixedRank.ofShortExact_obj_obj (E := .ofIsVectorBundleOfRank hi)
    (G := .ofIsVectorBundleOfRank hr) (shortExact_conormalHom R h)]
  exact FixedRank.isVectorBundleOfRank_obj_obj _

omit [Smooth p] in
/-- **The rank of the conormal sheaf in a smooth tower.** Let `i = j ≫ p` for immersions
`i : X ⟶ P` and `j : X ⟶ Q` and a morphism `p : Q ⟶ P` smooth of relative dimension `r`. The
conormal sheaf of `j` has rank `c + r` when that of `i` has rank `c`. -/
theorem isVectorBundleOfRank_conormal_of_comp_eq (r : ℕ) [SmoothOfRelativeDimension r p] {c : ℕ}
    (hi : isVectorBundleOfRank X c i.conormalModule) (h : j ≫ p = i) :
    isVectorBundleOfRank X (c + r) j.conormalModule := by
  -- The conormal sequence is stated over a base ring; every scheme is a scheme over `Spec ℤ`.
  let : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  let : Q.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from Q⟩
  have : p.IsOver (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.hom_ext _ _⟩
  have := SmoothOfRelativeDimension.smooth r p
  exact isVectorBundleOfRank_conormal_of_cokernel (ULift.{u} ℤ) hi h
    (isVectorBundleOfRank_pullback_cokernel_cotangentMap (ULift.{u} ℤ) p j r)

variable (R : Type u) [CommRing R] [P.Over (Spec (.of R))] [Q.Over (Spec (.of R))]
  [p.IsOver (Spec (.of R))]

include R in
/-- **The rank of the conormal sheaf in a smooth tower, from the relative dimensions of the ambient
schemes.** Let `P` and `Q` be smooth over `Spec R` of relative dimensions `n` and `n + r`, let
`p : Q ⟶ P` be smooth and let `i = j ≫ p`. The conormal sheaf of `j` has rank `c + r` when that of
`i` has rank `c`. -/
theorem isVectorBundleOfRank_conormal_of_add_eq {n r m c d : ℕ}
    [SmoothOfRelativeDimension n (P ↘ Spec (.of R))]
    [SmoothOfRelativeDimension m (Q ↘ Spec (.of R))]
    (hi : isVectorBundleOfRank X c i.conormalModule) (h : j ≫ p = i) (hr : n + r = m)
    (hd : c + r = d) :
    isVectorBundleOfRank X d j.conormalModule :=
  hd ▸ isVectorBundleOfRank_conormal_of_cokernel R hi h
    (isVectorBundleOfRank_pullback_cokernel_cotangentMap_of_add_eq R p j hr)

end

end AlgebraicGeometry.Scheme.Hom
