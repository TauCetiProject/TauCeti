/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.PairOfPants
public import TauCeti.Topology.Homotopy.HomotopyGroup.Conjugation.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.Conjugation.Homotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.Conjugation.LoopTrans
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
public import TauCeti.Topology.Homotopy.TimeReparam
import TauCeti.Topology.Path.Map
import TauCeti.Topology.PathSpace.Loop

/-!
# Transporting caps of loops along paths and along free homotopies of loops

The cap API of `TauCeti.Geometry.Symplectic.Floer.Cap.Loop` works with loops at one base
point `x`: a raw cap of a loop `γ` at `x` is a homotopy class of paths in the loop space `Ω X x`
from `γ` to the constant loop, and spheres at `x` act on raw caps by gluing at the centre. The
one-periodic orbits of a Hamiltonian have different base points, so comparing their caps, or
gluing them along a pair of pants whose seams run from the output orbit to the input orbits,
moves loops from one base point to another along a path `p` from `x` to `y`.

Conjugation by `p` moves a loop `γ` at `x` to the loop `p.conjLoop γ = p⁻¹ ⬝ (γ ⬝ p)` at `y`. It
moves a disc bounding `γ` to a disc bounding `p.conjLoop γ`: conjugate every loop of the disc,
then contract the conjugated constant loop along `Path.conjLoopContraction p`. This is
`TauCeti.Floer.RawCap.transport p`. A sphere glued to the disc moves by base-point change of
`π₂` along `p` (`TauCeti.Floer.RawCap.transport_vadd`), by
`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_loopSpaceTransport`. Base-point change does
not change the Hurewicz class of a sphere, so it does not change the class of the sphere in the
spherical period group `Γ` (`TauCeti.Floer.SphericalPeriodGroup.ofHomotopyGroup`). Hence
transport descends to cap classes, the raw caps modulo spheres of zero symplectic area and zero
first Chern number (`TauCeti.Floer.SphericalCapClass.transport`), where it is `Γ`-equivariant
(`TauCeti.Floer.SphericalCapClass.transport_vadd`, on a path-connected space) and a bijection
(`TauCeti.Floer.SphericalCapClass.transport_bijective`).

Transport is natural for gluing homotopies of loops
(`TauCeti.Floer.SphericalCapClass.transport_glue`). Together with the equivariance of gluing along
a pair of pants (`TauCeti.Floer.SphericalCapClass.pantsGlue_vadd_left`,
`TauCeti.Floer.SphericalCapClass.pantsGlue_vadd_right`), the equivariance of transport makes the
gluing `(q₁, q₂) ↦ pantsGlue P (transport p₁ q₁) (transport p₂ q₂)` of caps of orbits at the
endpoints of seams `p₁`, `p₂` equivariant in each input. So it is a cap-gluing map of the kind
taken by the product-class API of `TauCeti.Geometry.Symplectic.Floer.Cap.Basic`, such as
`TauCeti.Floer.productClass_eq_add_sub`.

A Floer cylinder, or an end of a pair of pants, is a homotopy of loops whose base point moves: a
`ContinuousMap.HomotopyWith` `F` of maps `I → X` through loops, from a loop `γ₀` at `x` to a loop
`γ₁` at `y`, whose seam `F.basepointPath` runs from `x` to `y`. Caps of `γ₀` lift along `F` to caps
of `γ₁`: transport a cap along the seam, which gives a cap of `F.basepointPath.conjLoop γ₀`, then
glue backwards the based homotopy of loops `F.conjLoopHom` from this loop to `γ₁`, that is, glue
`inv F.conjLoopHom`. This is `TauCeti.Floer.RawCap.transportAlong F` on raw caps and
`TauCeti.Floer.SphericalCapClass.transportAlong F` on cap classes. On cap classes it commutes with
recapping on a path-connected space (`TauCeti.Floer.SphericalCapClass.transportAlong_vadd`), and
it is a bijection from the cap classes of `γ₀` to those of `γ₁`
(`TauCeti.Floer.SphericalCapClass.transportAlong_bijective`). When the seam stays at `x`, transport
along `F` is gluing the homotopy of loops `F.loopPath` backwards
(`TauCeti.Floer.SphericalCapClass.transportAlong_of_forall_eq`), so the constant homotopy
transports every cap class to itself (`TauCeti.Floer.SphericalCapClass.transportAlong_refl`).

A free homotopy of loops `F` from the constant loop at a point `y` to a loop `γ` sweeps out a disc
bounding `γ` with centre `y`. Its cap class `TauCeti.Floer.SphericalCapClass.ofDisc F` is the
trivial cap class of the constant loop lifted along `F`. When the base point of every loop of `F`
is the base point `x` of `γ`, so that `F` is a path of based loops, it is the class of the raw cap
given by that path (`TauCeti.Floer.SphericalCapClass.ofDisc_of_forall_eq`).

Transport along a concatenated path `p.trans q` is transport along `p` and then along `q`, after
gluing the reparametrization `Path.conjLoopTransPath p q γ` between the conjugated loops
(`TauCeti.Floer.RawCap.transport_trans`, `TauCeti.Floer.SphericalCapClass.transport_trans`).
Consequently, transport along a free homotopy of loops `F` followed by transport along a path `p`
from the end of its seam is transport along the concatenated seam `F.basepointPath.trans p`,
glued to the based homotopy `F.conjLoopTransHom p`
(`TauCeti.Floer.SphericalCapClass.transport_transportAlong`): a cylinder followed by a seam is a
seam, which is how a cylinder glued into an input of a seamed pair of pants is read as a seamed
pair of pants.

Measured against a cap class `q₁` of the output, a cylinder `F` with input cap class `q₀` has the
class `q₁ -ᵥ transportAlong F q₀` in `Γ`.

Transport along a concatenation `F.trans G` of free homotopies of loops, a cylinder glued from two
cylinders at a common loop, is transport along `F` and then along `G`
(`TauCeti.Floer.RawCap.transportAlong_trans`,
`TauCeti.Floer.SphericalCapClass.transportAlong_trans`), by the computation of the based homotopy
class of a concatenation (`ContinuousMap.HomotopyWith.conjLoopHom_trans`). Transport along the
reversed homotopy `F.symm` undoes transport along `F`
(`TauCeti.Floer.RawCap.transportAlong_symm_transportAlong`,
`TauCeti.Floer.SphericalCapClass.transportAlong_symm_transportAlong`): the concatenation of `F`
and `F.symm` deforms to the constant homotopy by running `F` only up to a shrinking time.

Transport also commutes with gluing along a pair of pants `P : γ₀ ⟶ γ₁ ⬝ γ₂`: transporting the cap
glued from caps of `γ₁` and `γ₂` along `p` is gluing the transported caps along the conjugated pair
of pants `p.conjLoop P`, followed by the comparison `Path.conjLoopTransHom p γ₁ γ₂` of the
conjugate of `γ₁ ⬝ γ₂` with the concatenation of the conjugates
(`TauCeti.Floer.RawCap.transport_pantsGlue`, `TauCeti.Floer.SphericalCapClass.transport_pantsGlue`).
This moves a seamed pair of pants along a path from the base point of its output. Gluing backwards
the based homotopy of a free homotopy of loops `F` out of the output then shows that lifting a
glued cap along `F` is gluing the caps transported along the seam of `F` along a composite pair of
pants (`TauCeti.Floer.RawCap.transportAlong_pantsGlue`,
`TauCeti.Floer.SphericalCapClass.transportAlong_pantsGlue`), as when a cylinder is glued to the
output end. Conversely to `transport_trans`, transport along `p` and then along `q` is transport
along `p.trans q` glued to the reverse reparametrization
(`TauCeti.Floer.SphericalCapClass.transport_transport`), which turns the seams of the conjugated
pair of pants into the concatenated seams.

Transport depends on the path only through its homotopy class, up to a path of loops. A homotopy
`H` relative to the end points from `p` to `p'` conjugates by the path `H.eval s` at time `s`
(`Path.Homotopy.conjLoop`), and its trace at `γ` is a path of loops from `p.conjLoop γ` to
`p'.conjLoop γ`. Transport along `p` is transport along `p'` followed by gluing that path of loops
(`TauCeti.Floer.RawCap.transport_eq_comp_transport`,
`TauCeti.Floer.SphericalCapClass.transport_eq_glue_transport`). The seams of a pair of pants may
therefore be moved within their homotopy classes.

Transport along a free homotopy of loops depends only on the homotopy up to deformation through
free homotopies with the same end: along a continuous family `F μ` of free homotopies ending at
one loop, starting from loops `γ₀ μ` with caps `d μ`, both continuous in `μ`, the transported cap
does not change (`TauCeti.Floer.RawCap.transportAlong_fromPath_mk_eq_of_continuous`). The proof
writes the transported cap as the class of one path of loops at the base point of the end
(`TauCeti.Floer.RawCap.transportAlong_fromPath_mk`), the path of loops
`TauCeti.Floer.RawCap.transportPath F d`, which commutes with pointwise images of the homotopy and
the cap (`TauCeti.Floer.RawCap.transportPath_apply_of_apply`); these paths have fixed ends and vary
continuously with `μ`, so they are homotopic. When the ends `γ₁ μ` move too, the same paths of
loops represent the transported caps and, read as loops in `X`, vary continuously with `μ`
(`TauCeti.Floer.RawCap.exists_continuous_transportAlong_fromPath_mk`), so that the transported
caps can be fed into the previous statement. Two such continuous families of caps `d μ`, `d' μ` of
loops `γ μ` that move with `μ` have the same difference of cap classes at `μ = 0` and `μ = 1`
(`TauCeti.Floer.SphericalCapClass.mk_vsub_mk_eq_of_continuous`): the loops `γ μ`, followed from `μ`
to `1`, form a continuous family of free homotopies ending at `γ 1`, along which both caps are
transported to their values at `1`, and transport preserves differences of cap classes.

## Main definitions

* `TauCeti.Floer.RawCap.transport p`: transport of raw caps along a path `p`.
* `TauCeti.Floer.SphericalCapClass.transport p`: transport of cap classes along `p`.
* `TauCeti.Floer.RawCap.transportAlong F`, `TauCeti.Floer.SphericalCapClass.transportAlong F`:
  transport of raw caps and of cap classes along a free homotopy of loops `F`.
* `TauCeti.Floer.SphericalCapClass.ofDisc F`: the cap class of a disc swept out by a free
  homotopy of loops `F` from a constant loop.
* `TauCeti.Floer.RawCap.transportPath F d`: the path of loops whose class is the transport of the
  class of a path of loops `d` along a free homotopy of loops `F`.

## Main results

* `TauCeti.Floer.RawCap.transport_vadd`, `TauCeti.Floer.RawCap.transport_vsub_transport`:
  transport moves glued spheres by base-point change of `π₂`.
* `TauCeti.Floer.SphericalCapClass.transport_vadd`,
  `TauCeti.Floer.SphericalCapClass.transport_vsub_transport`: transport of cap classes commutes
  with recapping and preserves the classes by which cap classes differ.
* `TauCeti.Floer.RawCap.transport_bijective`, `TauCeti.Floer.SphericalCapClass.transport_bijective`:
  transport is a bijection of raw caps and of cap classes.
* `TauCeti.Floer.RawCap.transport_refl`, `TauCeti.Floer.SphericalCapClass.transport_refl`:
  transport along a constant path only reparametrizes.
* `TauCeti.Floer.RawCap.transport_trans`, `TauCeti.Floer.SphericalCapClass.transport_trans`:
  transport along a concatenated path is successive transport, up to a reparametrization.
* `TauCeti.Floer.RawCap.transport_eq_comp_transport`,
  `TauCeti.Floer.SphericalCapClass.transport_eq_glue_transport`: transport along homotopic paths
  agrees up to the path of loops traced by conjugation along the homotopy.
* `TauCeti.Floer.SphericalCapClass.transport_transport`: successive transport is transport along
  the concatenated path, up to the reverse reparametrization.
* `TauCeti.Floer.SphericalCapClass.transport_transportAlong`: transport along a free homotopy of
  loops and then along a path is transport along the concatenated seam.
* `TauCeti.Floer.SphericalCapClass.transportAlong_vsub_transportAlong`: transport along a free
  homotopy of loops preserves the classes by which cap classes differ.
* `TauCeti.Floer.SphericalCapClass.transportAlong_vadd`: on a path-connected space, transport
  along a free homotopy of loops commutes with recapping.
* `TauCeti.Floer.RawCap.transportAlong_bijective`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_bijective`: transport along a free homotopy of
  loops is a bijection of raw caps and of cap classes.
* `TauCeti.Floer.SphericalCapClass.transportAlong_of_forall_eq`: along a homotopy of loops with
  a fixed base point, transport is gluing backwards.
* `TauCeti.Floer.RawCap.transportAlong_trans`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_trans`: transport along a concatenation of free
  homotopies of loops is transport along each in turn.
* `TauCeti.Floer.RawCap.transportAlong_symm_transportAlong`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_symm_transportAlong`: transport along the
  reversed homotopy undoes transport along a free homotopy of loops.
* `TauCeti.Floer.SphericalCapClass.mk_vsub_mk_eq_of_continuous`: two continuous families of caps
  of a moving loop differ by a constant class.
* `TauCeti.Floer.SphericalCapClass.ofDisc_of_forall_eq`: the cap class of a based disc.
* `TauCeti.Floer.RawCap.transport_pantsGlue`, `TauCeti.Floer.SphericalCapClass.transport_pantsGlue`:
  transport commutes with gluing along a pair of pants.
* `TauCeti.Floer.RawCap.transportAlong_pantsGlue`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_pantsGlue`: transport along a free homotopy of
  loops commutes with gluing along a pair of pants.
* `TauCeti.Floer.RawCap.transportAlong_fromPath_mk`,
  `TauCeti.Floer.RawCap.transportAlong_fromPath_mk_eq_transportPath`: transport of the class of a
  path of loops along a free homotopy of loops is the class of one explicit path of loops.
* `TauCeti.Floer.RawCap.transportAlong_fromPath_mk_eq_of_continuous`,
  `TauCeti.Floer.RawCap.transportAlong_eq_of_continuous`,
  `TauCeti.Floer.RawCap.transportAlong_id_eq_of_continuous`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_eq_of_continuous`: transport is constant along
  a continuous family of free homotopies of loops ending at a fixed loop.
* `TauCeti.Floer.RawCap.transportAlong_id_congr`: transport of the trivial cap along a free
  homotopy of loops from a constant loop depends only on its values at the times in `(0, 1)`.
* `TauCeti.Floer.RawCap.exists_continuous_transportAlong_fromPath_mk`: along a continuous family
  of free homotopies of loops, the transported caps of a continuous family of paths of loops are
  the classes of a continuous family of paths of loops.
* `TauCeti.Floer.RawCap.exists_transportAlong_eq_of_continuous`: transport along the free
  homotopy of loops traced by a cylinder (`TauCeti.asymptoticLoopHomotopy`) is invariant under
  deformation of the cylinder with fixed asymptotic loops.
* `TauCeti.Floer.RawCap.transportAlong_eq_transportAlong_transportAlong_of_cut`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_eq_transportAlong_transportAlong_of_cut`:
  transport along the free homotopy traced by a cylinder is transport along the free homotopies
  traced by its halves below and above a height, in turn.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on capped loops.
* A. Hatcher, *Algebraic Topology*, Section 4.1, on the action of paths on `π₂`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy

namespace TauCeti.Floer

section Raw

variable {X : Type*} [TopologicalSpace X] {x y : X}

namespace RawCap

variable {γ γ₁ γ₂ : Ω X x}

/-- **Transport of a raw cap along a path** `p` from `x` to `y`: conjugate every loop of the
disc by `p`, then contract the conjugated constant loop along `Path.conjLoopContraction p`. The
result is a raw cap of the conjugated loop `p.conjLoop γ`. -/
def transport (p : Path x y) (D : RawCap γ) : RawCap (p.conjLoop γ) :=
  (FundamentalGroupoid.map p.conjLoop).map D ≫ Path.Homotopic.Quotient.mk p.conjLoopContraction

theorem transport_def (p : Path x y) (D : RawCap γ) :
    transport p D =
      (FundamentalGroupoid.map p.conjLoop).map D ≫
        Path.Homotopic.Quotient.mk p.conjLoopContraction :=
  (rfl)

/-- Transport is natural for gluing a homotopy of loops to a cap. -/
@[simp]
theorem transport_comp (p : Path x y) (u : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)
    (D : RawCap γ₂) :
    transport p (u ≫ D) = (FundamentalGroupoid.map p.conjLoop).map u ≫ transport p D := by
  rw [transport_def, transport_def, Functor.map_comp, Category.assoc]
  -- the objects `(FundamentalGroupoid.map p.conjLoop).obj ⟨γ⟩` and `⟨p.conjLoop γ⟩` agree by
  -- definition
  rfl

/-- **Transport moves a glued sphere by base-point change of `π₂`.** -/
@[simp]
theorem transport_vadd (p : Path x y) (a : Additive (π_ 2 X x)) (D : RawCap γ) :
    transport p (a +ᵥ D) = Additive.ofMul (homotopyGroupTransport p a.toMul) +ᵥ transport p D := by
  have h : p.loopSpaceTransport (fundamentalGroupLoopSpaceMulEquiv.symm a.toMul) =
      fundamentalGroupLoopSpaceMulEquiv.symm (homotopyGroupTransport p a.toMul) := by
    rw [MulEquiv.eq_symm_apply, fundamentalGroupLoopSpaceMulEquiv_loopSpaceTransport,
      MulEquiv.apply_symm_apply]
  rw [vadd_def, vadd_def, toMul_ofMul, transport_def, transport_def, Functor.map_comp,
    Category.assoc, Path.map_comp_conjLoopContraction, h]
  exact (Category.assoc _ _ _).symm

/-- Transport moves the sphere by which two raw caps differ by base-point change of `π₂`. -/
@[simp]
theorem transport_vsub_transport (p : Path x y) (D' D : RawCap γ) :
    transport p D' -ᵥ transport p D =
      Additive.ofMul (homotopyGroupTransport p (D' -ᵥ D).toMul) := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  have : Nonempty (RawCap (p.conjLoop γ)) := ⟨transport p D⟩
  conv_lhs => rw [← vsub_vadd (G := Additive (π_ 2 X x)) D' D, transport_vadd]
  exact vadd_vsub _ _

/-- **Transport of raw caps is a bijection.** When `γ` is not contractible, neither is
`p.conjLoop γ`, and both sets of raw caps are empty. -/
theorem transport_bijective (p : Path x y) : Function.Bijective (transport (γ := γ) p) := by
  -- base-point change of `π₂` is a bijection
  have hφ : Function.Bijective fun a : Additive (π_ 2 X x) ↦
      Additive.ofMul (homotopyGroupTransport p a.toMul) := by
    simpa only [Function.comp_def, homotopyGroupEquivOfPath_apply] using
      Additive.ofMul.bijective.comp ((homotopyGroupEquivOfPath p).bijective.comp
        Additive.toMul.bijective)
  -- a cap of `p.conjLoop γ` shows that `γ` is null-homotopic
  refine bijective_of_vadd hφ (transport_vadd p) fun ⟨D'⟩ ↦ RawCap.nonempty_iff.2 <|
    Path.Homotopic.of_conj_nullhomotopic (α := p.symm) ?_
  have hD := RawCap.nonempty_iff.1 ⟨D'⟩
  rw [Path.conjLoop_apply] at hD
  rw [Path.symm_symm]
  exact (Path.Homotopic.trans_assoc _ _ _).trans hD


/-- **Transport along the constant path** is gluing the reparametrization
`Path.conjLoopReflPath γ` backwards: conjugating by a constant path only reparametrizes every loop
of the disc. -/
theorem transport_refl (D : RawCap γ) :
    transport (Path.refl x) D =
      inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.conjLoopReflPath γ))) ≫
        D := by
  rw [IsIso.eq_inv_comp, transport_def]
  -- the objects of `Path.mk_conjLoopReflPath_comp_map D` are those of the goal only up to
  -- unfolding the functor `FundamentalGroupoid.map`, so the steps are chained as terms
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (Path.mk_conjLoopReflPath_comp_map D)).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (D ≫ ·) (Path.mk_conjLoopReflPath_comp_mk_conjLoopContraction x)).trans
          (Category.comp_id D)

/-- **Transport along a concatenated path** is transport along `p` and then along `q`, after
gluing the reparametrization `Path.conjLoopTransPath p q γ` between the conjugated loops. -/
theorem transport_trans {z : X} (p : Path x y) (q : Path y z) (D : RawCap γ) :
    transport (p.trans q) D =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p q γ)) ≫
        transport q (transport p D) := by
  -- the reparametrization is natural, and at the constant loop it carries the contraction of
  -- the conjugate by `p.trans q` to the contractions of the conjugates by `p` and by `q`; the
  -- objects of these morphisms agree only after unfolding `FundamentalGroupoid.map`, so the
  -- steps are chained as terms
  set c := (FundamentalGroupoid.map q.conjLoop).map
    (Path.Homotopic.Quotient.mk p.conjLoopContraction) ≫
      Path.Homotopic.Quotient.mk q.conjLoopContraction
  rw [transport_def]
  exact (congrArg (_ ≫ ·)
    (Path.mk_conjLoopTransPath_comp_map_conjLoopContraction p q).symm).trans <|
    (Category.assoc _ _ c).symm.trans <|
      (congrArg (· ≫ c) (Path.mk_conjLoopTransPath_comp_map p q D).symm).trans <|
        (Category.assoc _ _ c).trans <| congrArg (_ ≫ ·) <| (Category.assoc _ _ _).symm.trans <|
          congrArg (· ≫ _) ((FundamentalGroupoid.map q.conjLoop).map_comp _ _).symm

/-- **Transport along homotopic paths.** If `H` is a homotopy relative to the end points from `p`
to `p'`, transport along `p` is transport along `p'` after gluing the path of loops
`s ↦ (H.eval s).conjLoop γ` from `p.conjLoop γ` to `p'.conjLoop γ`, the trace at `γ` of
conjugation along `H` (`Path.Homotopy.conjLoop`). -/
theorem transport_eq_comp_transport {p p' : Path x y} (H : Path.Homotopy p p') (D : RawCap γ) :
    transport p D =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (H.conjLoop.evalAt γ)) ≫
        transport p' D := by
  -- Insert the comparison of the contractions at the constant loop, then move the trace of
  -- `H.conjLoop` across the conjugated disc by naturality of the traces of a homotopy. The
  -- objects of these morphisms agree only after unfolding `FundamentalGroupoid.map`, so the steps
  -- are chained as terms.
  rw [transport_def, transport_def]
  exact (congrArg (_ ≫ ·) H.mk_evalAt_conjLoop_comp_mk_conjLoopContraction.symm).trans <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (Path.Homotopic.Quotient.map_trans_evalAt H.conjLoop D)).trans
        (Category.assoc _ _ _)

/-- Transport along equal paths agrees up to the identification of the conjugated loops. -/
private theorem transport_eq_eqToHom_comp {p q : Path x y} (h : p = q) (D : RawCap γ) :
    transport p D =
      eqToHom (congrArg (fun r : Path x y => (⟨r.conjLoop γ⟩ : FundamentalGroupoid (Ω X y))) h) ≫
        transport q D := by
  subst h
  exact (Category.id_comp _).symm

end RawCap

end Raw

section FreeHomotopy

open ContinuousMap unitInterval

variable {X : Type*} [TopologicalSpace X] {x y : X} {γ₀ : Ω X x} {γ₁ : Ω X y}

namespace RawCap

/-- **Transport of a raw cap along a free homotopy of loops** `F` from `γ₀` to `γ₁`, a cylinder
whose seam `F.basepointPath` runs from the base point of `γ₀` to that of `γ₁`: transport the disc
along the seam, which gives a disc bounding `F.basepointPath.conjLoop γ₀`, then glue backwards
the based homotopy of loops `F.conjLoopHom` from this loop to `γ₁`, that is, precompose with
`inv F.conjLoopHom`. This is the lift of `F` to the caps:
following a cap of `γ₀` along the loops of `F` gives a cap of `γ₁`. -/
def transportAlong
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1) (D : RawCap γ₀) :
    RawCap γ₁ :=
  inv F.conjLoopHom ≫ transport F.basepointPath D

theorem transportAlong_def
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (D : RawCap γ₀) : transportAlong F D = inv F.conjLoopHom ≫ transport F.basepointPath D :=
  (rfl)

/-- **Transport along a free homotopy moves a glued sphere** by base-point change of `π₂` along the
seam of the homotopy. -/
@[simp]
theorem transportAlong_vadd
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (a : Additive (π_ 2 X x)) (D : RawCap γ₀) :
    transportAlong F (a +ᵥ D) =
      Additive.ofMul (homotopyGroupTransport F.basepointPath a.toMul) +ᵥ transportAlong F D := by
  rw [transportAlong_def, transportAlong_def, transport_vadd, comp_vadd]

/-- Transport along a free homotopy moves the sphere by which two raw caps differ by base-point
change of `π₂` along the seam of the homotopy. -/
@[simp]
theorem transportAlong_vsub_transportAlong
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1) (D' D : RawCap γ₀) :
    transportAlong F D' -ᵥ transportAlong F D =
      Additive.ofMul (homotopyGroupTransport F.basepointPath (D' -ᵥ D).toMul) := by
  rw [transportAlong_def, transportAlong_def, comp_vsub_comp, transport_vsub_transport]

/-- **Transport of raw caps along a free homotopy of loops is a bijection.** -/
theorem transportAlong_bijective
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1) :
    Function.Bijective (transportAlong F) :=
  (asIso F.conjLoopHom).homFromEquiv.bijective.comp (transport_bijective F.basepointPath)

/-- **Transport along a homotopy of loops with a fixed base point** is gluing the homotopy of
loops `F.loopPath h` backwards, the gluing of `TauCeti.Floer.RawCap`. -/
theorem transportAlong_of_forall_eq {γ₀ γ₁ : Ω X x}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (h : ∀ s, F (s, 0) = x)
    (D : RawCap γ₀) :
    transportAlong F D =
      inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.loopPath h))) ≫ D := by
  rw [transportAlong_def, F.conjLoopHom_of_forall_eq h,
    transport_eq_eqToHom_comp (F.basepointPath_eq_refl h), transport_refl]
  simp

/-- **Transport along the constant homotopy of a loop** is the identity. -/
@[simp]
theorem transportAlong_refl {γ : Ω X x} (D : RawCap γ) :
    transportAlong (HomotopyWith.refl (P := fun g : C(I, X) => g 0 = g 1) γ.toContinuousMap
      (γ.source.trans γ.target.symm)) D = D := by
  set F := HomotopyWith.refl (P := fun g : C(I, X) => g 0 = g 1) γ.toContinuousMap
    (γ.source.trans γ.target.symm)
  have h : ∀ s, F (s, 0) = x := fun _ => γ.source
  have hP : F.loopPath h = Path.refl γ :=
    Path.ext (funext fun _ => Path.ext (funext fun t => by simp [F]))
  have hid : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.refl γ)) =
      𝟙 (⟨γ⟩ : FundamentalGroupoid (Ω X x)) :=
    (FundamentalGroupoid.id_eq_path_refl _).symm
  rw [transportAlong_of_forall_eq _ h, hP, hid, IsIso.inv_id, Category.id_comp]

/-- **Transport along a concatenation of free homotopies of loops** is transport along the first
and then along the second: following a cap along the cylinder glued from two cylinders at a
common loop is following it along each of them in turn. -/
@[simp]
theorem transportAlong_trans {z : X} {γ₂ : Ω X z}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (G : HomotopyWith γ₁.toContinuousMap γ₂.toContinuousMap fun g => g 0 = g 1) (D : RawCap γ₀) :
    transportAlong (F.trans G) D = transportAlong G (transportAlong F D) := by
  rw [transportAlong_def, transportAlong_def, transportAlong_def, transport_comp,
    transport_eq_eqToHom_comp (F.basepointPath_trans G), transport_trans, IsIso.inv_comp_eq,
    HomotopyWith.conjLoopHom_trans]
  -- the class of `F` conjugated by the seam of `G` is stated to end at the object
  -- `⟨G.basepointPath.conjLoop γ₁⟩`, which is `(FundamentalGroupoid.map _).obj ⟨γ₁⟩` only up to
  -- unfolding, so the cancellations are rewritten with `erw`
  simp only [Category.assoc]
  erw [Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end RawCap

end FreeHomotopy

/-! ### Deforming a free homotopy of loops

A cylinder of Floer theory, such as the end of a plane or of a pair of pants, varies along its
moduli space, and the cap it carries to its output must not change along the way. Transport of
raw caps along a free homotopy of loops is the class of a single path of loops at the base point
of the output (`TauCeti.Floer.RawCap.transportAlong_fromPath_mk`), which depends continuously on
the homotopy and on the cap. A continuous family of free homotopies ending at a fixed loop,
starting from a continuous family of loops with a continuous family of caps, therefore transports
the first cap to the same raw cap as the last one
(`TauCeti.Floer.RawCap.transportAlong_fromPath_mk_eq_of_continuous`). The start may move, as for
the planes of a moduli space, whose end loops start at the constant loop at the image of the pole
(`TauCeti.Floer.RawCap.transportAlong_id_eq_of_continuous`); with a fixed start and a fixed cap
this is `TauCeti.Floer.RawCap.transportAlong_eq_of_continuous`. Reparametrizing the time of a free
homotopy by a self-map of `[0, 1]` fixing `0` and `1` (`ContinuousMap.HomotopyWith.reparamTime`) is
such a deformation, so it does not change the transport
(`TauCeti.Floer.RawCap.transportAlong_reparamTime`). So does a continuous deformation, with fixed
asymptotic loops, of the cylinder whose loops trace the free homotopy
(`TauCeti.Floer.RawCap.exists_transportAlong_eq_of_continuous`). Cutting that cylinder at a height
splits transport along it into transport along its two halves in turn
(`TauCeti.Floer.RawCap.transportAlong_eq_transportAlong_transportAlong_of_cut`). -/

section Deformation

open ContinuousMap unitInterval

variable {X : Type*} [TopologicalSpace X] {y : X} {γ₁ : Ω X y}

namespace RawCap

/-- **Transport along a free homotopy of loops as one path of loops.** Transporting the class of
a path of loops `d` from `γ₀` to the constant loop along `F` is the class of the reparametrization
`Path.conjLoopReflPath γ₁` followed by one path of loops at `y`: the reverse of the conjugated
path of loops `F.conjLoopPath`, then `d` conjugated by the seam of `F`, then the contraction of
the conjugated constant loop along the seam. -/
theorem transportAlong_fromPath_mk {x : X} {γ₀ : Ω X x}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (d : Path γ₀ (Path.refl x)) :
    transportAlong F (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.conjLoopReflPath γ₁)) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.conjLoopPath.symm.trans
          ((d.map F.basepointPath.conjLoop.continuous).trans
            F.basepointPath.conjLoopContraction))) := by
  rw [transportAlong_def, transport_def, HomotopyWith.conjLoopHom_def, IsIso.inv_comp,
    IsIso.inv_inv, FundamentalGroupoid.inv_fromPath_mk, FundamentalGroupoid.map_map,
    ← Path.Homotopic.Quotient.mk_map]
  -- composites of path classes are the classes of the concatenated paths
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    ← FundamentalGroupoid.comp_eq, ← FundamentalGroupoid.comp_eq]
  exact Category.assoc _ _ _

/-- **The path of loops of transport along a free homotopy of loops.** For a free homotopy of loops
`F` from `γ₀` to `γ₁` and a path of loops `d` from `γ₀` to the constant loop, the path of loops at
`y` from `γ₁` to the constant loop of `TauCeti.Floer.RawCap.transportAlong_fromPath_mk`: the
reparametrization `Path.conjLoopReflPath γ₁`, the reverse of the conjugated path of loops
`F.conjLoopPath`, `d` conjugated by the seam of `F`, and the contraction of the conjugated constant
loop along the seam. Its class is the transport of the class of `d` along `F`
(`TauCeti.Floer.RawCap.transportAlong_fromPath_mk_eq_transportPath`). -/
def transportPath {x : X} {γ₀ : Ω X x}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (d : Path γ₀ (Path.refl x)) : Path γ₁ (Path.refl y) :=
  (Path.conjLoopReflPath γ₁).trans (F.conjLoopPath.symm.trans
    ((d.map F.basepointPath.conjLoop.continuous).trans F.basepointPath.conjLoopContraction))

theorem transportPath_def {x : X} {γ₀ : Ω X x}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (d : Path γ₀ (Path.refl x)) :
    transportPath F d = (Path.conjLoopReflPath γ₁).trans (F.conjLoopPath.symm.trans
      ((d.map F.basepointPath.conjLoop.continuous).trans F.basepointPath.conjLoopContraction)) :=
  (rfl)

/-- Transporting the class of a path of loops `d` along a free homotopy of loops `F` is the class
of the path of loops `TauCeti.Floer.RawCap.transportPath F d`. -/
theorem transportAlong_fromPath_mk_eq_transportPath {x : X} {γ₀ : Ω X x}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (d : Path γ₀ (Path.refl x)) :
    transportAlong F (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (transportPath F d)) := by
  rw [transportAlong_fromPath_mk, FundamentalGroupoid.comp_eq,
    ← Path.Homotopic.Quotient.mk_trans, transportPath_def]

/-- **Transport paths of images.** If a free homotopy of loops `F` and a path of loops `d` are
pointwise the images under `v` of a free homotopy of loops `G` and a path of loops `d'`, every
loop of `TauCeti.Floer.RawCap.transportPath F d` is pointwise the image of the corresponding loop
of `TauCeti.Floer.RawCap.transportPath G d'`. -/
theorem transportPath_apply_of_apply {Z : Type*} [TopologicalSpace Z] (v : C(Z, X))
    {x : X} {x' y' : Z} {γ₀ : Ω X x} {γ₀' : Ω Z x'} {γ₁' : Ω Z y'}
    {F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    {G : HomotopyWith γ₀'.toContinuousMap γ₁'.toContinuousMap fun g => g 0 = g 1}
    {d : Path γ₀ (Path.refl x)} {d' : Path γ₀' (Path.refl x')} (hF : ∀ q, F q = v (G q))
    (hd : ∀ r t, d r t = v (d' r t)) (r t : I) :
    transportPath F d r t = v (transportPath G d' r t) := by
  have hγ₁ (t : I) : γ₁ t = v (γ₁' t) := by simpa using hF (1, t)
  have hy : v y' = y := by simpa using (hγ₁ 0).symm
  have hσ := F.basepointPath_apply_of_apply v hF
  -- Loops at `y` pointwise the images of loops at `y'` are their images under the loop map.
  have hΦ {ℓ : Ω X y} {ℓ' : Ω Z y'} (hℓ : ∀ t, ℓ t = v (ℓ' t)) : ℓ = v.loopMap hy ℓ' :=
    v.eq_loopMap_of_apply hy hℓ
  have key : transportPath F d r = v.loopMap hy (transportPath G d' r) :=
    Path.trans_apply_of_apply _
      (fun r ↦ hΦ (Path.conjLoopReflPath_apply_of_apply v hγ₁ r))
      (Path.trans_apply_of_apply _
        (Path.symm_apply_of_apply _ fun r ↦ hΦ (F.conjLoopPath_apply_of_apply v hF r))
        (Path.trans_apply_of_apply _
          (fun r ↦ hΦ (Path.conjLoop_apply_of_apply v hσ (hd r)))
          (fun r ↦ hΦ (Path.conjLoopContraction_apply_of_apply v hσ r)))) r
  rw [key, ContinuousMap.loopMap_apply]

/-- **Transport along a continuous family of free homotopies of loops, as paths of loops.** Let
`F μ`, for `μ` in a topological space `Λ`, be free homotopies of loops from loops `γ₀ μ` to loops
`γ₁ μ`, at moving base points `x μ` and `y μ`, continuous jointly in `μ` and their own variables,
and let `d μ` be paths of loops from `γ₀ μ` to the constant loops, continuous jointly in `μ` and
their two variables. Then the transported raw caps are the classes of paths of loops from `γ₁ μ`
to the constant loops which, read as loops in `X`, depend continuously on `μ` and on their two
variables: those of `TauCeti.Floer.RawCap.transportAlong_fromPath_mk`. -/
theorem exists_continuous_transportAlong_fromPath_mk {Λ : Type*} [TopologicalSpace Λ]
    {x : Λ → X} {γ₀ : ∀ μ, Ω X (x μ)} {y : Λ → X} {γ₁ : ∀ μ, Ω X (y μ)}
    (d : ∀ μ, Path (γ₀ μ) (Path.refl (x μ)))
    (hd : Continuous fun q : Λ × I × I ↦ d q.1 q.2.1 q.2.2)
    (F : ∀ μ, HomotopyWith (γ₀ μ).toContinuousMap (γ₁ μ).toContinuousMap fun g => g 0 = g 1)
    (hF : Continuous fun q : Λ × I × I ↦ F q.1 q.2) :
    ∃ e : ∀ μ, Path (γ₁ μ) (Path.refl (y μ)),
      Continuous (↿fun v : Λ × I ↦ e v.1 v.2) ∧
      ∀ μ, transportAlong (F μ)
          (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d μ))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e μ)) := by
  refine ⟨fun μ ↦ transportPath (F μ) (d μ), ?_, fun μ ↦
    transportAlong_fromPath_mk_eq_transportPath (F μ) (d μ)⟩
  · simp only [transportPath_def]
    have hp := HomotopyWith.basepointPath_continuous_family F hF
    -- The loops `γ₁ μ` are the ends of the free homotopies.
    have hγ₁ : Continuous fun w : Λ × I ↦ γ₁ w.1 w.2 :=
      (hF.comp (continuous_fst.prodMk ((continuous_const (y := (1 : I))).prodMk
        continuous_snd))).congr fun w ↦ by
          simp only [Function.comp_apply, HomotopyWith.apply_one, Path.coe_toContinuousMap]
    have hγ : Continuous fun w : Λ × ℝ ↦ (γ₁ w.1).extend w.2 :=
      hγ₁.comp (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))
    have h₁ : Continuous ↿fun v : Λ × I ↦ Path.conjLoopReflPath (γ₁ v.1) v.2 := by
      refine (hγ.comp (f := fun w : (Λ × I) × I ↦ (w.1.1, (σ w.1.2 : ℝ) * w.2 +
        (w.1.2 : ℝ) * Path.conjReparam w.2)) (by fun_prop)).congr fun w ↦ ?_
      simp only [Function.comp_apply, Function.HasUncurry.uncurry, Path.conjLoopReflPath_apply]
    have h₂ : Continuous ↿fun v : Λ × I ↦ (F v.1).conjLoopPath.symm v.2 :=
      Path.symm_apply_continuous_family (fun μ ↦ (F μ).conjLoopPath)
        (HomotopyWith.conjLoopPath_apply_continuous_family F hF)
    have h₃ : Continuous ↿fun v : Λ × I ↦
        ((d v.1).map (F v.1).basepointPath.conjLoop.continuous) v.2 :=
      Path.conjLoop_continuous_family (fun v : Λ × I ↦ (F v.1).basepointPath)
        (hp.comp (continuous_fst.fst.prodMk continuous_snd)) (fun v ↦ d v.1 v.2)
        (hd.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
    have h₄ : Continuous ↿fun v : Λ × I ↦ (F v.1).basepointPath.conjLoopContraction v.2 :=
      Path.conjLoopContraction_continuous_family (fun μ ↦ (F μ).basepointPath) hp
    have h₅ := Path.trans_apply_continuous_family
      (fun μ ↦ (d μ).map (F μ).basepointPath.conjLoop.continuous) h₃
      (fun μ ↦ (F μ).basepointPath.conjLoopContraction) h₄
    have h₆ := Path.trans_apply_continuous_family (fun μ ↦ (F μ).conjLoopPath.symm) h₂
      (fun μ ↦ ((d μ).map (F μ).basepointPath.conjLoop.continuous).trans
        (F μ).basepointPath.conjLoopContraction) h₅
    exact Path.trans_apply_continuous_family (fun μ ↦ Path.conjLoopReflPath (γ₁ μ)) h₁
      (fun μ ↦ (F μ).conjLoopPath.symm.trans
        (((d μ).map (F μ).basepointPath.conjLoop.continuous).trans
          (F μ).basepointPath.conjLoopContraction)) h₆

/-- **Transport is constant along a continuous family of free homotopies of loops.** Let `F μ`,
for `μ ∈ [0, 1]`, be free homotopies of loops from loops `γ₀ μ` at `x μ` to one loop `γ₁`, and
`d μ` paths of loops from `γ₀ μ` to the constant loop, both continuous jointly in `μ` and their
own variables. Then transporting the raw cap of `d 0` along `F 0` gives the same raw cap of `γ₁`
as transporting that of `d 1` along `F 1`. -/
theorem transportAlong_fromPath_mk_eq_of_continuous {x : I → X} {γ₀ : ∀ μ, Ω X (x μ)}
    (d : ∀ μ, Path (γ₀ μ) (Path.refl (x μ)))
    (hd : Continuous fun q : I × I × I ↦ d q.1 q.2.1 q.2.2)
    (F : ∀ μ, HomotopyWith (γ₀ μ).toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hF : Continuous fun q : I × I × I ↦ F q.1 q.2) :
    transportAlong (F 0) (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d 0))) =
      transportAlong (F 1) (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d 1))) := by
  -- the transported caps are classes of paths of loops with fixed ends varying continuously
  obtain ⟨e, he, hE⟩ := exists_continuous_transportAlong_fromPath_mk d hd F hF
  rw [hE 0, hE 1]
  exact congrArg _ (Path.Homotopic.Quotient.eq.2 (Path.homotopic_of_continuous_square _
    (Path.continuous_uncurry_iff.1 he) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ Path.source _)
    (fun _ ↦ Path.target _)))

/-- **Transport of a fixed cap is constant along a continuous family of free homotopies of
loops** from a fixed loop `γ₀` to a fixed loop `γ₁`. -/
theorem transportAlong_eq_of_continuous {x : X} {γ₀ : Ω X x}
    (F : I → HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hF : Continuous fun q : I × I × I ↦ F q.1 q.2) (D : RawCap γ₀) :
    transportAlong (F 0) D = transportAlong (F 1) D := by
  induction D using Path.Homotopic.Quotient.ind with | mk d =>
  exact transportAlong_fromPath_mk_eq_of_continuous (x := fun _ ↦ x) (fun _ ↦ d)
    ((Path.continuous_uncurry_iff.2 d.continuous).comp continuous_snd) F hF

/-- **Transport does not see a reparametrization of time.** Reparametrizing the time of a free
homotopy of loops `F` by a continuous `r : I → I` fixing `0` and `1` does not change transport of
raw caps along it. -/
@[simp]
theorem transportAlong_reparamTime {x : X} {γ₀ : Ω X x}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1) {r : I → I}
    (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1) (D : RawCap γ₀) :
    transportAlong (F.reparamTime r hr hr₀ hr₁) D = transportAlong F D := by
  -- The straight-line deformation `(1 - μ) r + μ id` of `r` to the identity fixes `0` and `1`.
  let ρ : I → I → I := fun μ s ↦ ⟨(1 - μ : ℝ) • (r s : ℝ) + (μ : ℝ) • (s : ℝ),
    convex_Icc (0 : ℝ) 1 (r s).property s.property (sub_nonneg.2 (unitInterval.le_one μ))
      (unitInterval.nonneg μ) (sub_add_cancel 1 (μ : ℝ))⟩
  have hρ : Continuous fun q : I × I ↦ ρ q.1 q.2 := by fun_prop
  let Φ : I → HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1 := fun μ ↦
    F.reparamTime (ρ μ) (hρ.comp (Continuous.prodMk_right μ)) (by ext; simp [ρ, hr₀])
      (by ext; simp [ρ, hr₁])
  have h₀ : Φ 0 = F.reparamTime r hr hr₀ hr₁ := HomotopyWith.ext fun q ↦ by
    simp only [Φ, HomotopyWith.reparamTime_apply]
    congr 2
    ext
    simp [ρ]
  have h₁ : Φ 1 = F := HomotopyWith.ext fun q ↦ by
    simp only [Φ, HomotopyWith.reparamTime_apply]
    congr 2
    ext
    simp [ρ]
  rw [← h₀, ← h₁]
  refine transportAlong_eq_of_continuous Φ ?_ D
  simp only [Φ, HomotopyWith.reparamTime_apply]
  exact F.continuous.comp
    ((hρ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))

/-- **Transport along a cylinder cut at a height.** Let `F` be a free homotopy of loops whose loop
at every time `r ∈ (0, 1)` is the loop of a cylinder `w` at the height `σ = log (r / (1 - r))`,
and let `F₀` and `F₁` be the free homotopies traced by the halves of `w` below and above the
height `a`, through the loop `ℓ` of `w` at that height: their loops at `r` are those of `w` at the
heights `min σ a` and `max σ a`. Then transport of raw caps along `F` is transport along `F₀`
followed by transport along `F₁`. -/
theorem transportAlong_eq_transportAlong_transportAlong_of_cut {x z : X} {γ₀ : Ω X x}
    {w : ℝ × ℝ → X} (a : ℝ) {ℓ : Ω X z} (hℓ : ∀ t : I, ℓ t = w (a, t))
    {F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    {F₀ : HomotopyWith γ₀.toContinuousMap ℓ.toContinuousMap fun g => g 0 = g 1}
    {F₁ : HomotopyWith ℓ.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    (hF : ∀ r t : I, (r : ℝ) ∈ Set.Ioo 0 1 → F (r, t) = w (Real.log (r / (1 - r)), t))
    (hF₀ : ∀ r t : I, (r : ℝ) ∈ Set.Ioo 0 1 →
      F₀ (r, t) = w (min (Real.log (r / (1 - r))) a, t))
    (hF₁ : ∀ r t : I, (r : ℝ) ∈ Set.Ioo 0 1 →
      F₁ (r, t) = w (max (Real.log (r / (1 - r))) a, t))
    (D : RawCap γ₀) : transportAlong F D = transportAlong F₁ (transportAlong F₀ D) := by
  obtain ⟨ρ, hρ, hρ₀, hρ₁, h⟩ := exists_trans_eq_reparamTime_of_cut a hℓ hF hF₀ hF₁
  rw [← transportAlong_trans, h, transportAlong_reparamTime]

/-- **Transport back along the reversed homotopy.** Lifting a raw cap along a free homotopy of
loops `F` and then along the reversed homotopy `F.symm` gives back the cap. -/
@[simp]
theorem transportAlong_symm_transportAlong {x : X} {γ₀ : Ω X x}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1) (D : RawCap γ₀) :
    transportAlong F.symm (transportAlong F D) = D := by
  -- Mathlib's contraction of the path of times `Path.id.trans Path.id.symm` to the constant
  -- time `0`, rel endpoints, deforms `F.trans F.symm`, through homotopies from `γ₀` to `γ₀`, to
  -- the constant homotopy.
  let H := (Path.Homotopy.reflTransSymm Path.id).symm
  have hH₀ (r : I) : H (0, r) = (Path.id.trans Path.id.symm) r := H.apply_zero r
  have hH₁ (r : I) : H (1, r) = 0 := H.apply_one r
  let Φ : I → HomotopyWith γ₀.toContinuousMap γ₀.toContinuousMap fun g => g 0 = g 1 := fun μ ↦
    { toFun := fun q ↦ F (H (μ, q.1), q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t ↦ by simp
      map_one_left := fun t ↦ by simp
      prop' := fun r ↦ F.prop (H (μ, r)) }
  have hΦ (μ : I) (q : I × I) : Φ μ q = F (H (μ, q.1), q.2) := (rfl)
  have h₀ : Φ 0 = F.trans F.symm := HomotopyWith.ext fun q ↦ by
    rw [hΦ, hH₀, HomotopyWith.trans_apply, Path.trans_apply]
    split_ifs <;>
      simp only [HomotopyWith.symm_apply, Path.symm_apply, Path.id_apply, Function.comp_apply]
  have h₁ : Φ 1 = HomotopyWith.refl (P := fun g : C(I, X) => g 0 = g 1) γ₀.toContinuousMap
      (γ₀.source.trans γ₀.target.symm) := HomotopyWith.ext fun q ↦ by
    simp [hΦ, hH₁]
  have hΦc : Continuous fun q : I × I × I ↦ Φ q.1 q.2 := by
    simp only [hΦ]
    fun_prop
  rw [← transportAlong_trans, ← h₀, transportAlong_eq_of_continuous Φ hΦc D, h₁,
    transportAlong_refl]

/-- **The trivial cap is transported to the same cap along a continuous family of free homotopies
of loops** from constant loops `Path.refl (c μ)`, at a moving point `c μ`, to a fixed loop `γ₁`. -/
theorem transportAlong_id_eq_of_continuous {c : I → X}
    (F : ∀ μ, HomotopyWith (Path.refl (c μ)).toContinuousMap γ₁.toContinuousMap
      fun g => g 0 = g 1)
    (hF : Continuous fun q : I × I × I ↦ F q.1 q.2) :
    transportAlong (F 0) (𝟙 _) = transportAlong (F 1) (𝟙 _) := by
  have hc : Continuous c := by
    refine (hF.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : I ↦
      ((0 : I), (0 : I))))).congr fun μ ↦ ?_
    simp
  exact transportAlong_fromPath_mk_eq_of_continuous (fun μ ↦ Path.refl (Path.refl (c μ)))
    ((hc.comp continuous_fst).congr fun q ↦ by simp) F hF


/-- **Transport of the trivial cap depends only on the times in `(0, 1)`.** Transport of the
trivial cap along two free homotopies of loops from constant loops at equal points to the same loop
`γ₁`, agreeing at the times in `(0, 1)`, gives the same raw cap. The two points are equal only
propositionally. -/
theorem transportAlong_id_congr {x x' : X} (h : x' = x)
    {F : HomotopyWith (Path.refl x).toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    {F' : HomotopyWith (Path.refl x').toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    (hF : ∀ ρ t : I, (ρ : ℝ) ∈ Set.Ioo 0 1 → F' (ρ, t) = F (ρ, t)) :
    transportAlong F' (𝟙 _) = transportAlong F (𝟙 _) := by
  subst h
  rw [HomotopyWith.ext_of_mem_Ioo hF]

open Filter in
/-- **Deforming the cylinder of a free homotopy of loops.** Let `F` be the free homotopy of loops
traced by the member `w 0` of a continuous family of cylinders `w μ` whose loops converge to the
fixed loops `γ₀` and `γ₁`, locally uniformly in the member. Then transport of a raw cap along `F`
is transport along the free homotopy traced by `w 1`. -/
theorem exists_transportAlong_eq_of_continuous {x : X} {γ₀ : Ω X x} (w : I → ℝ × ℝ → X)
    (hW : Continuous fun q : I × ℝ × ℝ ↦ w q.1 q.2)
    (hloop : ∀ μ s, w μ (s, 0) = w μ (s, 1))
    (H₀ : ∀ μ (t : I), Tendsto (fun q : I × ℝ × ℝ ↦ w q.1 q.2)
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ t)))
    (H₁ : ∀ μ (t : I), Tendsto (fun q : I × ℝ × ℝ ↦ w q.1 q.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : I, (r : ℝ) ∈ Set.Ioo 0 1 → F (r, t) = w 0 (Real.log (r / (1 - r)), t))
    (D : RawCap γ₀) :
    ∃ G : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1,
      (∀ r t : I, (r : ℝ) ∈ Set.Ioo 0 1 → G (r, t) = w 1 (Real.log (r / (1 - r)), t)) ∧
        transportAlong F D = transportAlong G D := by
  have hmk (μ : I) {l : Filter (ℝ × ℝ)} :
      Tendsto (fun z : ℝ × ℝ ↦ (μ, z)) l (𝓝 μ ×ˢ l) :=
    tendsto_const_nhds.prodMk tendsto_id
  let G : I → HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1 := fun μ ↦
    asymptoticLoopHomotopy (hW.comp (Continuous.prodMk_right μ)) (hloop μ)
      (fun t ↦ (H₀ μ t).comp (hmk μ)) (fun t ↦ (H₁ μ t).comp (hmk μ))
  refine ⟨G 1, fun r t hr ↦ asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr t, ?_⟩
  rw [eq_asymptoticLoopHomotopy _ _ _ _ hF]
  exact transportAlong_eq_of_continuous G
    (continuous_asymptoticLoopHomotopy_family (x := fun _ ↦ x) (y := fun _ ↦ y)
      (γ₀ := fun _ ↦ γ₀) (γ₁ := fun _ ↦ γ₁) (fun μ ↦ hW.comp (Continuous.prodMk_right μ)) hloop
      (fun μ t ↦ (H₀ μ t).comp (hmk μ)) (fun μ t ↦ (H₁ μ t).comp (hmk μ)) hW
      (γ₀.continuous.comp continuous_snd) (γ₁.continuous.comp continuous_snd) H₀ H₁) D

end RawCap

end Deformation

section Spherical

variable {X : Type} [TopologicalSpace X] {x y : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}

namespace SphericalCapClass

variable {γ γ₁ γ₂ : Ω X x}

/-- **Transport of cap classes along a path** `p` from `x` to `y`, computed on representatives by
`TauCeti.Floer.RawCap.transport`. It is well defined because base-point change of `π₂` does not
change the class of a sphere in the period group. -/
def transport (p : Path x y) :
    SphericalCapClass ω c γ → SphericalCapClass ω c (p.conjLoop γ) :=
  Quotient.map' (RawCap.transport p) fun _ D' ⟨k, hk⟩ =>
    ⟨⟨Additive.ofMul (homotopyGroupTransport p (k : Additive (π_ 2 X x)).toMul), by
      rw [AddMonoidHom.mem_ker, SphericalPeriodGroup.ofHomotopyGroup_homotopyGroupTransport,
        ofMul_toMul]
      exact k.property⟩, by
      rw [← hk]
      exact (RawCap.transport_vadd p _ D').symm⟩

@[simp]
theorem transport_mk (p : Path x y) (D : RawCap γ) :
    transport p (mk ω c D) = mk ω c (RawCap.transport p D) := by
  rw [mk_def, mk_def, transport, Quotient.map'_mk'']

/-- Transport preserves the class of the period group by which two cap classes differ. -/
@[simp]
theorem transport_vsub_transport (p : Path x y) (q' q : SphericalCapClass ω c γ) :
    transport p q' -ᵥ transport p q = q' -ᵥ q := by
  induction q' using induction_on with | h D' =>
  induction q using induction_on with
  | h D => rw [transport_mk, transport_mk, mk_vsub_mk, mk_vsub_mk, RawCap.transport_vsub_transport,
      SphericalPeriodGroup.ofHomotopyGroup_homotopyGroupTransport, ofMul_toMul]

/-- Transport is natural for gluing a homotopy of loops to a cap class. -/
@[simp]
theorem transport_glue (p : Path x y) (u : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)
    (q : SphericalCapClass ω c γ₂) :
    transport p (glue u q) = glue (u.map p.conjLoop) (transport p q) := by
  induction q using induction_on with
  | h D =>
    rw [glue_mk, transport_mk, transport_mk, glue_mk, RawCap.transport_comp,
      FundamentalGroupoid.map_map]
    -- as in `RawCap.transport_comp`, the two sides differ only in how the objects are written
    rfl

/-- **Transport of cap classes is a bijection.** When `γ` is not contractible, neither is
`p.conjLoop γ`, and both sets of cap classes are empty. -/
theorem transport_bijective (p : Path x y) :
    Function.Bijective (transport (ω := ω) (c := c) (γ := γ) p) :=
  bijective_of_vsub (transport_mk p) (RawCap.transport_bijective p).2 (φ := id) (fun _ ↦ id)
    (transport_vsub_transport p)

/-- **Transport of cap classes along a concatenated path** is transport along `p` and then along
`q`, after gluing the reparametrization `Path.conjLoopTransPath p q γ` between the conjugated
loops. -/
theorem transport_trans {z : X} (p : Path x y) (q : Path y z) (qc : SphericalCapClass ω c γ) :
    transport (p.trans q) qc =
      glue (FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p q γ)))
        (transport q (transport p qc)) := by
  induction qc using induction_on with
  | h D => rw [transport_mk, transport_mk, transport_mk, glue_mk, RawCap.transport_trans]

/-- **Transport along `p` and then along `q`** is transport along the concatenated path
`p.trans q`, glued to the reverse of the reparametrization `Path.conjLoopTransPath p q γ`. -/
theorem transport_transport {z : X} (p : Path x y) (q : Path y z) (qc : SphericalCapClass ω c γ) :
    transport q (transport p qc) =
      glue (Groupoid.inv (FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p q γ))))
        (transport (p.trans q) qc) := by
  rw [transport_trans, ← glue_comp, Groupoid.inv_comp, glue_id]

/-- **Transport along the constant path** is gluing the reparametrization
`Path.conjLoopReflPath γ` backwards. -/
theorem transport_refl (q : SphericalCapClass ω c γ) :
    transport (Path.refl x) q =
      glue (inv (FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (Path.conjLoopReflPath γ)))) q := by
  induction q using induction_on with
  | h D => rw [transport_mk, glue_mk, RawCap.transport_refl]

/-- **Transport of cap classes along homotopic paths.** If `H` is a homotopy relative to the end
points from `p` to `p'`, transport along `p` is transport along `p'` followed by gluing the trace at
`γ` of conjugation along `H` (`Path.Homotopy.conjLoop`), a path of loops from `p.conjLoop γ` to
`p'.conjLoop γ`. -/
theorem transport_eq_glue_transport {p p' : Path x y} (H : Path.Homotopy p p')
    (q : SphericalCapClass ω c γ) :
    transport p q =
      glue (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (H.conjLoop.evalAt γ)))
        (transport p' q) := by
  induction q using induction_on with
  | h D => rw [transport_mk, transport_mk, glue_mk, RawCap.transport_eq_comp_transport H]

variable [PathConnectedSpace X]

/-- **Transport of cap classes commutes with recapping.** -/
@[simp]
theorem transport_vadd (p : Path x y) (g : SphericalPeriodGroup ω c)
    (q : SphericalCapClass ω c γ) : transport p (g +ᵥ q) = g +ᵥ transport p q := by
  obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x g
  induction q using induction_on with
  | h D => rw [ofHomotopyGroup_vadd_mk, transport_mk, transport_mk, RawCap.transport_vadd,
      ← ofHomotopyGroup_vadd_mk, SphericalPeriodGroup.ofHomotopyGroup_homotopyGroupTransport,
      ofMul_toMul]

end SphericalCapClass

end Spherical


section FreeHomotopy

open ContinuousMap unitInterval

variable {X : Type} [TopologicalSpace X] {x y : X} {γ₀ : Ω X x} {γ₁ : Ω X y}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}

namespace SphericalCapClass

/-- **Transport of cap classes along a free homotopy of loops** `F` from `γ₀` to `γ₁`: transport
along the seam `F.basepointPath`, then glue backwards the based homotopy of loops
`F.conjLoopHom`, that is, glue `inv F.conjLoopHom`. It is
computed on representatives by `TauCeti.Floer.RawCap.transportAlong`
(`TauCeti.Floer.SphericalCapClass.transportAlong_mk`). -/
def transportAlong (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1) :
    SphericalCapClass ω c γ₀ → SphericalCapClass ω c γ₁ :=
  glue (inv F.conjLoopHom) ∘ transport F.basepointPath

theorem transportAlong_def
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (q : SphericalCapClass ω c γ₀) :
    transportAlong F q = glue (inv F.conjLoopHom) (transport F.basepointPath q) :=
  (rfl)

@[simp]
theorem transportAlong_mk
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (D : RawCap γ₀) : transportAlong F (mk ω c D) = mk ω c (RawCap.transportAlong F D) := by
  rw [transportAlong, Function.comp_apply, transport_mk, glue_mk, RawCap.transportAlong_def]

/-- Transport along a free homotopy preserves the class of the period group by which two cap
classes differ. -/
@[simp]
theorem transportAlong_vsub_transportAlong
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (q' q : SphericalCapClass ω c γ₀) :
    transportAlong F q' -ᵥ transportAlong F q = q' -ᵥ q := by
  rw [transportAlong, Function.comp_apply, Function.comp_apply, glue_vsub_glue,
    transport_vsub_transport]

/-- **Transport along a homotopy of loops with a fixed base point** is gluing the homotopy of
loops `F.loopPath h` backwards. -/
theorem transportAlong_of_forall_eq {γ₀ γ₁ : Ω X x}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (h : ∀ s, F (s, 0) = x)
    (q : SphericalCapClass ω c γ₀) :
    transportAlong F q =
      glue (inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.loopPath h)))) q := by
  induction q using induction_on with
  | h D => rw [transportAlong_mk, glue_mk, RawCap.transportAlong_of_forall_eq F h]

/-- **Transport along the constant homotopy of a loop** is the identity. -/
@[simp]
theorem transportAlong_refl {γ : Ω X x} (q : SphericalCapClass ω c γ) :
    transportAlong (HomotopyWith.refl (P := fun g : C(I, X) => g 0 = g 1) γ.toContinuousMap
      (γ.source.trans γ.target.symm)) q = q := by
  induction q using induction_on with
  | h D => rw [transportAlong_mk, RawCap.transportAlong_refl]

/-- **Transport of cap classes along a concatenation of free homotopies of loops** is transport
along the first and then along the second. -/
@[simp]
theorem transportAlong_trans {z : X} {γ₂ : Ω X z}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (G : HomotopyWith γ₁.toContinuousMap γ₂.toContinuousMap fun g => g 0 = g 1)
    (q : SphericalCapClass ω c γ₀) :
    transportAlong (F.trans G) q = transportAlong G (transportAlong F q) := by
  induction q using induction_on with
  | h D => rw [transportAlong_mk, transportAlong_mk, transportAlong_mk,
      RawCap.transportAlong_trans]

variable (ω c) in
/-- **The cap class of a disc.** A free homotopy of loops `F` from the constant loop at `y` to a
loop `γ` sweeps out a disc bounding `γ`, with centre `y`. Its cap class is the trivial cap class of
the constant loop, the class of the identity raw cap, lifted along `F`. -/
def ofDisc {x y : X} {γ : Ω X x}
    (F : HomotopyWith (Path.refl y).toContinuousMap γ.toContinuousMap fun g => g 0 = g 1) :
    SphericalCapClass ω c γ :=
  transportAlong F (mk ω c (𝟙 _))

theorem ofDisc_def {x y : X} {γ : Ω X x}
    (F : HomotopyWith (Path.refl y).toContinuousMap γ.toContinuousMap fun g => g 0 = g 1) :
    ofDisc ω c F = transportAlong F (mk ω c (𝟙 _)) :=
  (rfl)

/-- **The cap class of a based disc.** If the base point of every loop of `F` is the base point `x`
of `γ`, then `F` is a path of loops at `x` from the constant loop to `γ`, and the cap class of the
disc it sweeps out is the class of the raw cap given by this path, run from `γ` to the constant
loop. -/
theorem ofDisc_of_forall_eq {x : X} {γ : Ω X x}
    (F : HomotopyWith (Path.refl x).toContinuousMap γ.toContinuousMap fun g => g 0 = g 1)
    (h : ∀ s, F (s, 0) = x) :
    ofDisc ω c F =
      mk ω c (inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.loopPath h)))) := by
  rw [ofDisc, transportAlong_of_forall_eq F h, glue_mk, Category.comp_id]

/-- **Transport of cap classes along a free homotopy of loops is a bijection** from the cap
classes of `γ₀` to those of `γ₁`. When `γ₀` is not contractible, neither is `γ₁`, and both sets
of cap classes are empty. -/
theorem transportAlong_bijective
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1) :
    Function.Bijective (transportAlong (ω := ω) (c := c) F) :=
  (glueEquiv (inv F.conjLoopHom)).bijective.comp (transport_bijective F.basepointPath)

/-- **Transport along a free homotopy of loops and then along a path** `p` is transport along the
concatenated path `F.basepointPath.trans p`, glued to the based homotopy `F.conjLoopTransHom p`
from `p.conjLoop γ₁` to the conjugate of `γ₀` along the concatenated path. -/
theorem transport_transportAlong {z : X}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1) (p : Path y z)
    (q : SphericalCapClass ω c γ₀) :
    transport p (transportAlong F q) =
      glue (F.conjLoopTransHom p) (transport (F.basepointPath.trans p) q) := by
  rw [transportAlong_def, transport_glue, transport_trans, HomotopyWith.conjLoopTransHom_def]
  refine Eq.symm ((glue_comp _ _ _).trans (congrArg (glue _) ?_))
  rw [← glue_comp, Groupoid.inv_comp, glue_id]

/-- **Transport of a cap class is constant along a continuous family of free homotopies of
loops** from a fixed loop `γ₀` to a fixed loop `γ₁`
(`TauCeti.Floer.RawCap.transportAlong_eq_of_continuous`). -/
theorem transportAlong_eq_of_continuous
    (F : I → HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hF : Continuous fun q : I × I × I ↦ F q.1 q.2) (q : SphericalCapClass ω c γ₀) :
    transportAlong (F 0) q = transportAlong (F 1) q := by
  induction q using induction_on with | h D =>
  rw [transportAlong_mk, transportAlong_mk, RawCap.transportAlong_eq_of_continuous F hF]

/-- **Transport does not see a reparametrization of time.** Reparametrizing the time of a free
homotopy of loops `F` by a continuous `r : I → I` fixing `0` and `1` does not change transport of
cap classes along it. -/
@[simp]
theorem transportAlong_reparamTime
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1) {r : I → I}
    (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1) (q : SphericalCapClass ω c γ₀) :
    transportAlong (F.reparamTime r hr hr₀ hr₁) q = transportAlong F q := by
  induction q using induction_on with | h D =>
  rw [transportAlong_mk, transportAlong_mk, RawCap.transportAlong_reparamTime F hr hr₀ hr₁]

/-- **Transport along a cylinder cut at a height.** Transport of cap classes along the free
homotopy of loops traced by a cylinder is transport along the free homotopies traced by its halves
below and above a height `a`, in turn
(`TauCeti.Floer.RawCap.transportAlong_eq_transportAlong_transportAlong_of_cut`). -/
theorem transportAlong_eq_transportAlong_transportAlong_of_cut {z : X} {w : ℝ × ℝ → X} (a : ℝ)
    {ℓ : Ω X z} (hℓ : ∀ t : I, ℓ t = w (a, t))
    {F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    {F₀ : HomotopyWith γ₀.toContinuousMap ℓ.toContinuousMap fun g => g 0 = g 1}
    {F₁ : HomotopyWith ℓ.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    (hF : ∀ r t : I, (r : ℝ) ∈ Set.Ioo 0 1 → F (r, t) = w (Real.log (r / (1 - r)), t))
    (hF₀ : ∀ r t : I, (r : ℝ) ∈ Set.Ioo 0 1 →
      F₀ (r, t) = w (min (Real.log (r / (1 - r))) a, t))
    (hF₁ : ∀ r t : I, (r : ℝ) ∈ Set.Ioo 0 1 →
      F₁ (r, t) = w (max (Real.log (r / (1 - r))) a, t))
    (q : SphericalCapClass ω c γ₀) :
    transportAlong F q = transportAlong F₁ (transportAlong F₀ q) := by
  induction q using induction_on with | h D =>
  rw [transportAlong_mk, transportAlong_mk, transportAlong_mk,
    RawCap.transportAlong_eq_transportAlong_transportAlong_of_cut a hℓ hF hF₀ hF₁]

/-- **Transport back along the reversed homotopy.** Lifting a cap class along a free homotopy of
loops `F` and then along the reversed homotopy `F.symm` gives back the cap class. -/
@[simp]
theorem transportAlong_symm_transportAlong
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (q : SphericalCapClass ω c γ₀) : transportAlong F.symm (transportAlong F q) = q := by
  induction q using induction_on with | h D =>
  rw [transportAlong_mk, transportAlong_mk, RawCap.transportAlong_symm_transportAlong]

/-- **Two continuous families of caps of a moving loop differ by a constant class.** Let `d μ` and
`d' μ`, for `μ ∈ [0, 1]`, be paths of loops from loops `γ μ` at moving base points `x μ` to the
constant loops, both continuous jointly in `μ` and their two variables. Then the class of the
period group by which the cap classes of `d' μ` and `d μ` differ is the same for `μ = 0` and
`μ = 1`. This is used to show that classes assembled from moving pieces are constant along
continuous families. -/
theorem mk_vsub_mk_eq_of_continuous {x : I → X} {γ : ∀ μ, Ω X (x μ)}
    (d d' : ∀ μ, Path (γ μ) (Path.refl (x μ)))
    (hd : Continuous fun q : I × I × I ↦ d q.1 q.2.1 q.2.2)
    (hd' : Continuous fun q : I × I × I ↦ d' q.1 q.2.1 q.2.2) :
    mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d' 0))) -ᵥ
        mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d 0))) =
      mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d' 1))) -ᵥ
        mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (d 1))) := by
  -- The loops `γ μ` are the starts of the paths of loops `d μ`.
  have hγ : Continuous fun w : I × I ↦ γ w.1 w.2 :=
    (hd.comp (continuous_fst.prodMk ((continuous_const (y := (0 : I))).prodMk
      continuous_snd))).congr fun w ↦ by simp
  -- The time `(1 - s) μ + s` runs from `μ` to `1`.
  let ρ : I → I → I := fun μ s ↦ Set.Icc.convexComb μ 1 s
  have hρ : Continuous fun q : I × I ↦ ρ q.1 q.2 :=
    Set.Icc.continuous_convexComb_prod.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hρ₀ (μ : I) : ρ μ 0 = μ := Set.Icc.convexComb_zero μ 1
  have hρ₁ (μ : I) : ρ μ 1 = 1 := Set.Icc.convexComb_one μ 1
  -- The loops from `γ μ` to `γ 1` form a continuous family of free homotopies of loops.
  let H : ∀ μ, HomotopyWith (γ μ).toContinuousMap (γ 1).toContinuousMap fun g => g 0 = g 1 :=
    fun μ ↦
      { toFun := fun q ↦ γ (ρ μ q.1) q.2
        continuous_toFun := hγ.comp ((hρ.comp (continuous_const.prodMk continuous_fst)).prodMk
          continuous_snd)
        map_zero_left := fun t ↦ congrArg (fun ν ↦ γ ν t) (hρ₀ μ)
        map_one_left := fun t ↦ congrArg (fun ν ↦ γ ν t) (hρ₁ μ)
        prop' := fun s ↦ by simp }
  have hH : Continuous fun q : I × I × I ↦ H q.1 q.2 :=
    hγ.comp ((hρ.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  have hH₁ : H 1 = HomotopyWith.refl (P := fun g : C(I, X) => g 0 = g 1) (γ 1).toContinuousMap
      ((γ 1).source.trans (γ 1).target.symm) :=
    HomotopyWith.ext fun q ↦ congrArg (fun ν ↦ γ ν q.2) (Set.Icc.convexComb_eq 1 q.1)
  -- Both caps are transported along `H 0` to their values at `μ = 1`.
  have hT (e : ∀ μ, Path (γ μ) (Path.refl (x μ)))
      (he : Continuous fun q : I × I × I ↦ e q.1 q.2.1 q.2.2) :
      mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e 1))) =
        transportAlong (H 0)
          (mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e 0)))) := by
    rw [transportAlong_mk, RawCap.transportAlong_fromPath_mk_eq_of_continuous e he H hH, hH₁,
      RawCap.transportAlong_refl]
  rw [hT d hd, hT d' hd', transportAlong_vsub_transportAlong]

variable [PathConnectedSpace X]

/-- **Transport along a free homotopy commutes with recapping.** -/
@[simp]
theorem transportAlong_vadd
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (g : SphericalPeriodGroup ω c) (q : SphericalCapClass ω c γ₀) :
    transportAlong F (g +ᵥ q) = g +ᵥ transportAlong F q := by
  rw [transportAlong, Function.comp_apply, Function.comp_apply, transport_vadd, glue_vadd]

end SphericalCapClass

end FreeHomotopy

/-! ### Transport and gluing along a pair of pants -/

section PantsGlue

namespace RawCap

variable {X : Type*} [TopologicalSpace X] {x y : X} {γ₀ γ₁ γ₂ : Ω X x}

/-- **Transport commutes with gluing along a pair of pants.** Transporting along a path `p` the
cap glued from caps `D₁` and `D₂` along a pair of pants `P : γ₀ ⟶ γ₁ ⬝ γ₂` is gluing the transported
caps along the conjugated pair of pants, followed by the comparison
`Path.conjLoopTransHom p γ₁ γ₂` of the conjugate of `γ₁ ⬝ γ₂` with the concatenation of the
conjugates. -/
theorem transport_pantsGlue (p : Path x y)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    transport p (pantsGlue P D₁ D₂) =
      pantsGlue ((FundamentalGroupoid.map p.conjLoop).map P ≫ p.conjLoopTransHom γ₁ γ₂)
        (transport p D₁) (transport p D₂) := by
  simp only [transport_def, pantsGlue_def, Functor.map_comp, Category.assoc]
  -- as in `Path.conjLoopTransHom_refl_comp_pathHmul_comp_eqToHom`, the objects of the remaining
  -- side agree with those of `pantsGlue_def` and `HSpace.pathHmul_comp` only after unfolding the
  -- H-space structure of the loop space, hence `erw`
  erw [pantsGlue_def, HSpace.pathHmul_comp]
  rw [← Path.conjLoopTransHom_refl_comp_pathHmul_comp_eqToHom]
  -- in `(map p.conjLoop).map (pathHmul D₁ D₂) ≫ p.conjLoopTransHom _ _` the middle object is the
  -- image of `hmul (refl, refl)` on one side and `p.conjLoop (refl ⬝ refl)` on the other, equal
  -- only after unfolding, so neither `Category.assoc` nor the naturality lemma rewrites there and
  -- the reassociation around the naturality square is written as a term
  exact ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Path.map_pathHmul_comp_conjLoopTransHom p D₁ D₂)).trans (Category.assoc _ _ _)))).trans
    (congrArg (fun k => _ ≫ _ ≫ k) (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm

/-- **Transport along a free homotopy of loops commutes with gluing along a pair of pants.**
Lifting the cap glued from caps `D₁` and `D₂` along a pair of pants `P : γ₀ ⟶ γ₁ ⬝ γ₂` along a
free homotopy of loops `F` out of `γ₀` is gluing the caps transported along the seam of `F` along
a composite pair of pants: the reverse of `F.conjLoopHom`, then `P` conjugated along the seam,
then the comparison `Path.conjLoopTransHom` of the conjugate of `γ₁ ⬝ γ₂` with the concatenation
of the conjugates. -/
theorem transportAlong_pantsGlue {γ₀' : Ω X y}
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₀'.toContinuousMap
      fun g => g 0 = g 1)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    transportAlong F (pantsGlue P D₁ D₂) =
      pantsGlue (inv F.conjLoopHom ≫ (FundamentalGroupoid.map F.basepointPath.conjLoop).map P ≫
          F.basepointPath.conjLoopTransHom γ₁ γ₂)
        (transport F.basepointPath D₁) (transport F.basepointPath D₂) := by
  rw [transportAlong_def, transport_pantsGlue, comp_pantsGlue]

end RawCap

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {x y : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {γ₀ γ₁ γ₂ : Ω X x}

/-- **Transport commutes with gluing cap classes along a pair of pants**, as for raw caps
(`TauCeti.Floer.RawCap.transport_pantsGlue`). -/
theorem transport_pantsGlue (p : Path x y)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) :
    transport p (pantsGlue P q₁ q₂) =
      pantsGlue ((FundamentalGroupoid.map p.conjLoop).map P ≫ p.conjLoopTransHom γ₁ γ₂)
        (transport p q₁) (transport p q₂) := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with | h D₂ =>
  rw [pantsGlue_mk, transport_mk, transport_mk, transport_mk, pantsGlue_mk,
    RawCap.transport_pantsGlue]

/-- **Transport along a free homotopy of loops commutes with gluing cap classes along a pair of
pants**, as for raw caps (`TauCeti.Floer.RawCap.transportAlong_pantsGlue`). -/
theorem transportAlong_pantsGlue {γ₀' : Ω X y}
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₀'.toContinuousMap
      fun g => g 0 = g 1)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) :
    transportAlong F (pantsGlue P q₁ q₂) =
      pantsGlue (inv F.conjLoopHom ≫ (FundamentalGroupoid.map F.basepointPath.conjLoop).map P ≫
          F.basepointPath.conjLoopTransHom γ₁ γ₂)
        (transport F.basepointPath q₁) (transport F.basepointPath q₂) := by
  rw [transportAlong_def, transport_pantsGlue, glue_pantsGlue]

end SphericalCapClass

end PantsGlue

end TauCeti.Floer
